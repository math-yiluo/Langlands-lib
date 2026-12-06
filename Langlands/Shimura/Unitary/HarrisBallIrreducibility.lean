import Langlands.Shimura.Unitary.HarrisBallCompactFinite
import Langlands.Shimura.Unitary.HarrisBallPointEvaluation
import Langlands.Representation.Archimedean.SmoothVectors

/-! # Irreducibility of the weighted Harris ball representation -/

noncomputable section

open MeasureTheory Langlands.Archimedean
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {I : Type} [DecidableEq I] {d : I}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "V" => (Fin r → ℂ)
local notation "B" => harrisNegativeBallSet r
local notation "L²" => Lp F 2 (ballMeasure r)
local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "K" => harrisUnitaryCompact (r + 1) I d

variable (W : BallSectionWeight r F) (τ : BallLeviAction r F)
variable (hW : ∀ z, W.toFun z = τ.toFun (ballLeviTrivialization z))

local notation "P" => ballPolynomialSpace W

/-- The inclusion of the weighted constants into the polynomial closure. -/
def ballPolynomialConstant : F →ₗ[ℂ] P :=
  (Submodule.inclusion (ballHomogeneousDegree_le_ballPolynomialSpace W 0)).comp
    (ballWeightedConstants W)

theorem range_ballPolynomialConstant :
    LinearMap.range (ballPolynomialConstant W) = ballPolynomialDegree W 0 := by
  ext φ
  change (∃ v, ballPolynomialConstant W v = φ) ↔ φ.val ∈ ballHomogeneousDegree W 0
  rw [ballHomogeneousDegree_zero, LinearMap.mem_range]
  exact exists_congr fun _ => Subtype.ext_iff

variable [FiniteDimensional ℂ F]

include hW in
theorem ballPolynomialConstant_injective : Function.Injective (ballPolynomialConstant W) := by
  intro v w h
  have he := congrArg (fun φ : P => ballEvaluateOrigin W τ hW φ.val) h
  change ballEvaluateOrigin W τ hW (ballPolynomialToLp W 1 v) =
    ballEvaluateOrigin W τ hW (ballPolynomialToLp W 1 w) at he
  simpa only [ballEvaluateOrigin_constants] using he

/-- Only the degree-zero part contributes to a coefficient against a weighted constant. -/
theorem ballPolynomialConstant_inner (v : F) (φ : P) :
    ⟪ballPolynomialConstant W v, φ⟫_ℂ =
      ⟪ballPolynomialConstant W v, ballPolynomialConstant W (ballEvaluateOrigin W τ hW φ.val)⟫_ℂ := by
  have he : ballWeightedConstants W (ballEvaluateOrigin W τ hW φ.val) =
      (ballHomogeneousDegree W 0).orthogonalProjectionOnto φ.val :=
    (ballWeightedConstantsEquiv W τ hW).apply_symm_apply _
  change ⟪(ballWeightedConstants W v : L²), φ.val⟫_ℂ =
    ⟪ballWeightedConstants W v, ballWeightedConstants W (ballEvaluateOrigin W τ hW φ.val)⟫_ℂ
  rw [he, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

variable (hτ : τ.IsRegular)

local notation "π" => ballUnitaryPolynomialAction W τ hτ hW (d := d)

private theorem ballLeviFactor_eq_of_stabilizer {a : A} (ha : a ∈ ballStabilizerSet r) (z : V) :
    ballLeviFactor a z = a := by
  have hc := (ballStabilizerSet_subset_complexLeviSet ha).2
  have hz (i : Fin r) := (offDiag_eq_zero_of_commute hc i).2
  have hd : ballDenom a z = ballDenom a 0 := by
    simp [ballDenom_eq, hz]
  have hf : ballFactor a z = ballFactor a 0 := by
    ext i j
    simp [ballFactor, hz]
  rw [ballLeviFactor, hd, hf, ← ballLeviFactor, ballLeviFactor_zero_of_commute hc]

omit [FiniteDimensional ℂ F] in
/-- On constants the compact action is the coefficient representation. -/
theorem ballUnitaryPolynomialAction_constant (k : K) (v : F) :
    π (k : G) (ballPolynomialConstant W v) =
      ballPolynomialConstant W (τ.toFun (ballUnitaryCompactMatrix k) v) := by
  apply Subtype.ext
  change ballInducedOperator τ.stabilizerAction (harrisUnitaryMatrix_preserves_signature k.val)
      (ballWeightedToLp W (ballPolynomialVector 1 v)) =
    ballWeightedToLp W (ballPolynomialVector 1 (τ.toFun (ballUnitaryCompactMatrix k) v))
  apply ballInducedOperator_ballWeightedToLp τ W hW
  intro z _
  have h := ballLeviFactor_eq_of_stabilizer (ballUnitaryCompactMatrix_mem k)
  change ballPolynomialVector 1 _ z =
    τ.toFun (ballLeviFactor (ballUnitaryCompactMatrix k) _) (ballPolynomialVector 1 v _)
  rw [h]
  simp [ballPolynomialVector]

variable [Nontrivial F] (hirr : τ.IsIrreducibleOnStabilizer)

include hirr in
/-- The origin evaluations of all translates separate vectors of the weighted
polynomial closure. -/
theorem eq_zero_of_ballEvaluateOrigin_translates {φ : P}
    (hφ : ∀ g : G, ballEvaluateOrigin W τ hW (π g φ).val = 0) : φ = 0 := by
  have hall (z : HarrisNegativeBall r) : ballEvaluateAt W τ hW z φ.val = 0 := by
    have ha := ballReflection_preserves z.property
    let g : G := ballUnitaryLift (ballReflection z.val) ha
    have hn := norm_ballEvaluateOrigin_induced W τ hW hirr hτ
      (harrisUnitaryMatrix_preserves_signature g) φ.property
    change ‖ballEvaluateOrigin W τ hW (π g φ).val‖ =
      ‖ballPointValues W τ hW φ.val (harrisBallCoordinates ((ballUnitaryMatrix r d g)⁻¹, 0))‖ at hn
    have hz := (mem_harrisNegativeBallSet_iff _).1 z.property
    have hinv : (ballReflection z.val)⁻¹ = ballReflection z.val :=
      Matrix.inv_eq_left_inv (ballReflection_mul_self hz)
    rw [hφ g, norm_zero, show ballUnitaryMatrix r d g = ballReflection z.val from
      ballUnitaryMatrix_lift _ ha, hinv, harrisBallCoordinates_ballReflection_zero hz,
      ballPointValues, dite_eq_left z.property] at hn
    exact norm_eq_zero.mp hn.symm
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ballPointValues_ae_eq W τ hW hirr hτ φ.property,
    ae_mem_harrisNegativeBallSet, Lp.coeFn_zero F 2 (ballMeasure r)] with z hz hzB hzero
  change φ.val z = (0 : L²) z
  rw [hzero, ← hz, ballPointValues, dite_eq_left hzB]
  exact hall ⟨z, hzB⟩

include hirr in
/-- Coefficients against weighted constants of all translates separate vectors. -/
theorem eq_zero_of_ballPolynomialConstant_coefficients {φ : P}
    (hφ : ∀ (g : G) (v : F), ⟪ballPolynomialConstant W v, π g φ⟫_ℂ = 0) : φ = 0 := by
  apply eq_zero_of_ballEvaluateOrigin_translates W τ hW hτ hirr (d := d)
  intro g
  let v := ballEvaluateOrigin W τ hW (π g φ).val
  have hz : ⟪ballPolynomialConstant W v, ballPolynomialConstant W v⟫_ℂ = 0 :=
    (ballPolynomialConstant_inner W τ hW v (π g φ)).symm.trans (hφ g v)
  exact ballPolynomialConstant_injective W τ hW ((inner_self_eq_zero.mp hz).trans (map_zero _).symm)

include hirr in
/-- Irreducibility of the coefficient action on the origin stabilizer implies
topological irreducibility of the norm-one group action on the closure. -/
theorem isTopologicallyIrreducible_ballUnitaryPolynomialAction :
    IsTopologicallyIrreducible π := by
  refine ⟨Function.Injective.nontrivial (ballPolynomialConstant_injective W τ hW), ?_⟩
  intro S hclosed hS
  let : CompleteSpace P := IsComplete.completeSpace_coe
    ((Submodule.isClosed_topologicalClosure _).isComplete)
  let : CompleteSpace S := hclosed.isComplete.completeSpace_coe
  let T := S.starProjection
  let U (g : G) : P →ₗᵢ[ℂ] P :=
    ⟨(π g).toLinearMap, norm_ballUnitaryPolynomialAction W τ hτ hW g⟩
  have hmap (g : G) : S.map (U g).toLinearMap = S := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨φ, hφ, rfl⟩
      exact hS g _ hφ
    · intro φ hφ
      refine ⟨π g⁻¹ φ, hS g⁻¹ _ hφ, ?_⟩
      change π g (π g⁻¹ φ) = φ
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
  have hcomm (g : G) (φ : P) : T (π g φ) = π g (T φ) :=
    starProjection_commutes_of_map_eq (U g) S (hmap g) φ
  obtain ⟨k, u, η, hu, hk, hscalar, hpow, hη⟩ := exists_ballUnitaryCompactPhase (d := d) τ hirr
  have hdeg := ballPolynomialDegree_eq_eigenspace W τ hτ hW ballUnitaryCompactMatrix
    ballUnitaryCompactMatrix_mem hu hk hscalar hpow hη 0
  have hT {φ : P} (hφ : φ ∈ ballPolynomialDegree W 0) : T φ ∈ ballPolynomialDegree W 0 := by
    rw [hdeg, Module.End.mem_eigenspace_iff] at hφ ⊢
    change π (k : G) φ = _ at hφ
    change π (k : G) (T φ) = _
    rw [← hcomm (k : G), hφ, map_smul]
  let c := ballPolynomialConstant W
  let S₀ := S.comap c
  have hstab (a : A) (ha : a ∈ ballStabilizerSet r) (v : F) (hv : v ∈ S₀) :
      τ.toFun a v ∈ S₀ := by
    obtain ⟨k', hk'⟩ : a ∈ Set.range (ballUnitaryCompactMatrix (d := d)) := by
      rwa [range_ballUnitaryCompactMatrix]
    change c v ∈ S at hv
    change c (τ.toFun a v) ∈ S
    rw [← hk', ← ballUnitaryPolynomialAction_constant W τ hW hτ]
    exact hS k' _ hv
  rcases hirr S₀ hstab with hbot | htop
  · have hc (v : F) : T (c v) = 0 := by
      have hv : c v ∈ ballPolynomialDegree W 0 := by
        rw [← range_ballPolynomialConstant]
        exact LinearMap.mem_range_self _ _
      have ht := hT hv
      rw [← range_ballPolynomialConstant] at ht
      obtain ⟨w, hw⟩ := ht
      have hw₀ : w ∈ S₀ := by
        change c w ∈ S
        rw [hw]
        exact S.starProjection_apply_mem _
      rw [hbot, Submodule.mem_bot] at hw₀
      rw [← hw, hw₀, map_zero]
    left
    refine (S.eq_bot_iff).mpr fun φ hφ => ?_
    apply eq_zero_of_ballPolynomialConstant_coefficients W τ hW hτ hirr (d := d)
    intro g v
    change ⟪c v, π g φ⟫_ℂ = 0
    rw [← S.starProjection_eq_self_iff.mpr (hS g _ hφ),
      ← S.inner_starProjection_left_eq_right, show S.starProjection (c v) = 0 from hc v,
      inner_zero_left]
  · have hc (v : F) : T (c v) = c v := by
      apply S.starProjection_eq_self_iff.mpr
      change v ∈ S₀
      rw [htop]
      trivial
    right
    refine eq_top_iff.mpr fun φ _ => ?_
    have he : φ - T φ = 0 := by
      apply eq_zero_of_ballPolynomialConstant_coefficients W τ hW hτ hirr (d := d)
      intro g v
      change ⟪c v, π g (φ - T φ)⟫_ℂ = 0
      rw [map_sub, ← hcomm, inner_sub_right, ← S.inner_starProjection_left_eq_right,
        show S.starProjection (c v) = c v from hc v, sub_self]
    rw [sub_eq_zero] at he
    exact he ▸ S.starProjection_apply_mem _

end Langlands.Shimura
