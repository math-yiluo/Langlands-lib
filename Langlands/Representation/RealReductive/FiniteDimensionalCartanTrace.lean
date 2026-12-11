import Langlands.Representation.RealReductive.CompactCartanWeightBasis
import Langlands.Representation.CyclicRestriction
import Langlands.Representation.RealReductive.CartanConjugationParameters
import Langlands.Representation.RealReductive.CompactCartanBottomTensorWeight
import Langlands.Representation.RealReductive.CyclicCompactCartanWeights
import Langlands.Representation.RealReductive.FiniteDimensionalHarishChandraAction

/-! # The finite-dimensional trace on a compact Cartan slice -/

noncomputable section

open Langlands.Archimedean Langlands.CyclicRestriction
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
  (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (F : HilbertRepresentation.{v, w} G)
  [FiniteDimensional ℂ F.Space]

local notation "V" => harishChandraSpace R F.toFrechet
local notation "ι" => Fin (Module.finrank ℂ F.Space)
local notation "e" => R.finiteDimensionalHarishChandraEquiv F

variable {R 𝔱 F}

/-- The group exponential acts on a Cartan weight vector by the exponential of its weight. -/
theorem finiteDimensionalAction_exp_of_mem_weight
    {ρ : Representation ℂ R.maximalCompact V}
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hHC : IsHarishChandraModuleOf R F.toFrechet ρ d) {x : V} {ν : 𝔱 →ₗ[ℝ] ℂ}
    (hx : x ∈ R.compactCartanWeightSpace d ν) (X : 𝔱) :
    F.action (R.exp (X : R.lieAlgebra)) (e x) = Complex.exp (ν X) • e x := by
  let A := finiteDimensionalLieDerivative (F := F) d (X : R.lieAlgebra)
  have hA : A (e x) = ν X • e x := by
    change e (d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) ((e).symm (e x))) = _
    rw [LinearEquiv.symm_apply_apply, (R.mem_compactCartanWeightSpace.mp hx) X, map_smul]
  have hpow (m : ℕ) : (A ^ m) (e x) = (ν X) ^ m • e x := by
    induction m with
    | zero => rw [pow_zero, pow_zero, one_smul]; rfl
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hA, smul_smul, pow_succ]
  rw [finiteDimensionalAction_exp hHC]
  let ev := ContinuousLinearMap.apply ℂ F.Space (e x)
  change ev (NormedSpace.exp A) = _
  rw [NormedSpace.exp_eq_tsum ℂ, ev.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) A)]
  simp only [map_smul, hpow, ev, ContinuousLinearMap.apply_apply, smul_smul]
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
  simpa only [smul_eq_mul] using
    (NormedSpace.expSeries_summable' (𝕂 := ℂ) (ν X)).tsum_smul_const (e x)

set_option maxHeartbeats 600000 in
/-- The compact Cartan subgroup preserves the simultaneous weight spaces. -/
theorem finiteDimensionalAction_preserves_compactCartanWeight
    {ρ : Representation ℂ R.maximalCompact V}
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hHC : IsHarishChandraModuleOf R F.toFrechet ρ d)
    (b : R.compactCartanSubgroup 𝔱) {x : V} {ν : 𝔱 →ₗ[ℝ] ℂ}
    (hx : x ∈ R.compactCartanWeightSpace d ν) :
    (e).symm (F.action (b : G) (e x)) ∈ R.compactCartanWeightSpace d ν := by
  let y := (e).symm (F.action (b : G) (e x))
  apply R.mem_compactCartanWeightSpace.mpr
  intro X
  let Xr := (X : R.lieAlgebra)
  let T := d ((1 : ℂ) ⊗ₜ[ℝ] Xr)
  have hd (z : V) :
      HasDerivAt (fun t : ℝ => F.action (R.exp (t • Xr)) (e z)) (e (T z)) 0 := by
    have h := hasDerivAt_action_exp_smul F (hasLieDerivativeFrechet_dπ hHC Xr z) 0
    rw [zero_smul, R.exp_zero, map_one] at h
    exact h
  have hcomm (t : ℝ) : (b : G) * R.exp (t • Xr) = R.exp (t • Xr) * (b : G) := by
    have h := R.exp_adjoint_eq (b : G) (t • Xr)
    rw [map_smul, (R.mem_compactCartanSubgroup.mp b.2).2 Xr X.2] at h
    calc
      (b : G) * R.exp (t • Xr) =
          ((b : G) * R.exp (t • Xr) * (b : G)⁻¹) * (b : G) := by group
      _ = _ := by rw [← h]
  have happ (t : ℝ) :
      F.action (R.exp (t • Xr)) (e y) = F.action (b : G) (F.action (R.exp (t • Xr)) (e x)) := by
    rw [show e y = F.action (b : G) (e x) from (e).apply_symm_apply _,
      ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, hcomm]
  have hd' := ((F.action (b : G)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hd x)
  have hd'' : HasDerivAt (fun t : ℝ => F.action (R.exp (t • Xr)) (e y))
      (F.action (b : G) (e (T x))) 0 :=
    (funext happ).symm ▸ hd'
  change T y = ν X • y
  apply (e).injective
  have he := (hd y).unique hd''
  rw [show T x = ν X • x from (R.mem_compactCartanWeightSpace.mp hx) X, map_smul, map_smul] at he
  rw [map_smul, show e y = F.action (b : G) (e x) from (e).apply_symm_apply _]
  exact he

variable (R 𝔱 F)

/-- A weight basis for the finite-dimensional trace expansion, with its lowest Cartan character. -/
structure FiniteDimensionalCartanTraceData (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (ν₀ : 𝔱 →ₗ[ℝ] ℂ) where
  basis : Module.Basis ι ℂ F.Space
  weight : ι → 𝔱 →ₗ[ℝ] ℂ
  lowest : ι
  weight_lowest : weight lowest = ν₀
  eq_lowest_of_weight_eq : ∀ i, weight i = ν₀ → i = lowest
  rootShift : ∀ i, ∃ roots : List (𝔱 →ₗ[ℝ] ℂ), (∀ α ∈ roots, α ∈ Δ) ∧
    weight i = ν₀ + roots.sum
  action_exp : ∀ (X : 𝔱) i,
    F.action (R.exp (X : R.lieAlgebra)) (basis i) = Complex.exp (weight i X) • basis i
  lowestCharacter : R.compactCartanSubgroup 𝔱 →* ℂˣ
  continuous_lowestCharacter : Continuous lowestCharacter
  differential_lowestCharacter : R.IsCharacterDifferential 𝔱 lowestCharacter ν₀
  action_lowest : ∀ b : R.compactCartanSubgroup 𝔱,
    F.action (b : G) (basis lowest) = (lowestCharacter b : ℂ) • basis lowest

variable {R 𝔱 F} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {ν₀ : 𝔱 →ₗ[ℝ] ℂ}

namespace FiniteDimensionalCartanTraceData

variable (D : R.FiniteDimensionalCartanTraceData 𝔱 F Δ ν₀)

/-- The diagonal coefficient of the action in the weight basis. -/
def coefficient (g : G) (i : ι) : ℂ := D.basis.coord i (F.action g (D.basis i))

omit [FiniteDimensional ℂ F.Space] in
theorem coefficient_lowest (b : R.compactCartanSubgroup 𝔱) :
    D.coefficient (b : G) D.lowest = (D.lowestCharacter b : ℂ) := by
  simp [coefficient, D.action_lowest b, Module.Basis.coord_apply]

theorem trace_mul_exp (g : G) (X : 𝔱) :
    Matrix.trace (F.finiteDimensionalMatrix (g * R.exp (X : R.lieAlgebra))) =
      ∑ i, D.coefficient g i * Complex.exp (D.weight i X) := by
  change Matrix.trace (LinearMap.toMatrix (stdOrthonormalBasis ℂ F.Space).toBasis
    (stdOrthonormalBasis ℂ F.Space).toBasis (F.action (g * R.exp (X : R.lieAlgebra))).toLinearMap) = _
  rw [← LinearMap.trace_eq_matrix_trace, LinearMap.trace_eq_matrix_trace ℂ D.basis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, map_mul,
    ContinuousLinearMap.coe_coe, mul_apply_eq_comp, D.action_exp, map_smul,
    Finsupp.smul_apply, smul_eq_mul, coefficient, Module.Basis.coord_apply, mul_comm]

/-- Conjugating the argument by a Cartan normalizer element transports each weight. -/
theorem trace_mul_exp_conj {n : G} (hn : R.conjSubalgebra n 𝔱 = 𝔱) (g : G) (X : 𝔱) :
    Matrix.trace (F.finiteDimensionalMatrix (g * R.exp (X : R.lieAlgebra))) =
      ∑ i, D.coefficient (n⁻¹ * g * n) i * Complex.exp (R.cartanConjForms hn (D.weight i) X) := by
  let a := g * R.exp (X : R.lieAlgebra)
  have hc : Matrix.trace (F.finiteDimensionalMatrix (n⁻¹ * a * n)) =
      Matrix.trace (F.finiteDimensionalMatrix a) := by
    simp only [map_mul]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  rw [← hc]
  have he : n⁻¹ * a * n = (n⁻¹ * g * n) *
      R.exp (((R.cartanConjLieEquiv hn).symm X) : R.lieAlgebra) := by
    rw [R.coe_cartanConjLieEquiv_symm, R.exp_adjoint_eq, inv_inv]
    dsimp [a]
    group
  rw [he, D.trace_mul_exp]
  rfl

end FiniteDimensionalCartanTraceData

set_option maxHeartbeats 1000000 in
/-- An irreducible finite-dimensional representation generated by a lowest
weight vector has a trace expansion with a unique lowest Cartan character. -/
theorem nonempty_finiteDimensionalCartanTraceData [ConnectedSpace G]
    {ρ : Representation ℂ R.maximalCompact V}
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hF : F.IsIrreducible) (hHC : IsHarishChandraModuleOf R F.toFrechet ρ d)
    {f : V} (hf : f ≠ 0) (hη : f ∈ R.compactCartanWeightSpace d ν₀)
    (hkill : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), d Y f = 0) :
    Nonempty (R.FiniteDimensionalCartanTraceData 𝔱 F Δ ν₀) := by
  classical
  obtain ⟨hweights, hline⟩ := R.compactCartanWeightSpaces_of_cyclic_lowestWeight h𝔱 hΔ hη hkill
    (finiteDimensionalCyclicLieSubmodule_eq_top hF hHC hf)
  have : FiniteDimensional ℂ F.toFrechet.Space := ‹FiniteDimensional ℂ F.Space›
  have : FiniteDimensional ℂ V := FiniteDimensional.of_injective (V).subtype Subtype.val_injective
  obtain ⟨J, b, wt, j₀, hb₀, hb⟩ := R.exists_compactCartanWeightBasis_containing hf hη hweights.1
  have hbot : wt j₀ = ν₀ := by
    apply LinearMap.ext
    intro X
    have h := (R.mem_compactCartanWeightSpace.mp (hb j₀)) X
    rw [hb₀] at h
    exact smul_left_injective ℂ hf (h.symm.trans ((R.mem_compactCartanWeightSpace.mp hη) X))
  have huniq (j : J) (hj : wt j = ν₀) : j = j₀ := by
    by_contra hn
    have hm := hb j
    rw [hj, hline] at hm
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hm
    have he := congrArg (b.coord j) hz
    rw [← hb₀, map_smul] at he
    simp [Module.Basis.coord_apply, hn, Finsupp.single_eq_of_ne] at he
  have : Finite J := Module.Finite.finite_basis b
  let : Fintype J := Fintype.ofFinite J
  let k := Fintype.equivFinOfCardEq
    ((Module.finrank_eq_card_basis b).symm.trans (LinearEquiv.finrank_eq e))
  let c := (b.reindex k).map e
  let i₀ := k j₀
  have hc (i : ι) : c i = e (b (k.symm i)) := by
    rw [show c = (b.reindex k).map e by rfl, Module.Basis.map_apply, Module.Basis.reindex_apply]
  have hc₀ : c i₀ = e f := by rw [hc, k.symm_apply_apply, hb₀]
  have hfx : e f ≠ 0 := fun h => hf ((e).injective (h.trans (e).map_zero.symm))
  let π := (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp F.action).comp
    (R.compactCartanSubgroup 𝔱).subtype
  have hstab (g : R.compactCartanSubgroup 𝔱) : g ∈ eigenlineStabilizer π (e f) := by
    have hm := finiteDimensionalAction_preserves_compactCartanWeight hHC g hη
    rw [hline] at hm
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
    have ha' : F.action (g : G) (e f) = a • e f := by
      have h := congrArg e ha
      rwa [map_smul, (e).apply_symm_apply, eq_comm] at h
    have hn : a ≠ 0 := by
      intro hz
      have hh := congrArg (F.action (g : G)⁻¹) ha'
      rw [hz, zero_smul, map_zero, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one] at hh
      exact hfx hh
    exact ⟨Units.mk0 a hn, ha'⟩
  let ψ := eigenlineCharacter hfx hstab
  have hψ (g : R.compactCartanSubgroup 𝔱) :
      F.action (g : G) (e f) = (ψ g : ℂ) • e f :=
    eigenlineCharacter_apply_smul hfx hstab g
  have hψc : Continuous (fun g : R.compactCartanSubgroup 𝔱 => (ψ g : ℂ)) := by
    have hcoef (g : R.compactCartanSubgroup 𝔱) :
        c.coord i₀ (F.action (g : G) (c i₀)) = (ψ g : ℂ) := by
      rw [show F.action (g : G) (c i₀) = (ψ g : ℂ) • c i₀ by rw [hc₀, hψ g], map_smul]
      simp [Module.Basis.coord_apply]
    simp_rw [← hcoef]
    exact (c.coord i₀).continuous_of_finiteDimensional.comp
      (F.continuous_action.comp (continuous_subtype_val.prodMk continuous_const))
  refine ⟨⟨c, wt ∘ k.symm, i₀, ?_, ?_, ?_, ?_, ψ, ?_, ?_, ?_⟩⟩
  · show wt (k.symm (k j₀)) = ν₀
    rwa [k.symm_apply_apply]
  · intro i hi
    exact k.symm.injective ((huniq _ hi).trans (k.symm_apply_apply j₀).symm)
  · intro i
    apply hweights.2
    intro h
    change R.compactCartanWeightSpace d (wt (k.symm i)) = ⊥ at h
    have hm := hb (k.symm i)
    rw [h, Submodule.mem_bot] at hm
    exact b.ne_zero _ hm
  · intro X i
    rw [hc]
    exact finiteDimensionalAction_exp_of_mem_weight hHC (hb (k.symm i)) X
  · refine Units.continuous_iff.mpr ⟨hψc, ?_⟩
    simpa only [Function.comp_def, map_inv, Units.val_inv_eq_inv_val] using
      hψc.comp (continuous_inv (G := R.compactCartanSubgroup 𝔱))
  · intro X g hg
    apply smul_left_injective ℂ hfx
    change (ψ g : ℂ) • e f = Complex.exp (ν₀ X) • e f
    rw [← hψ g, hg]
    exact finiteDimensionalAction_exp_of_mem_weight hHC hη X
  · intro g
    rw [hc₀]
    exact hψ g

end Langlands.RealReductive.RealReductiveGroup
