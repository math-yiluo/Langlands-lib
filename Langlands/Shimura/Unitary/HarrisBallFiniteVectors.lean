import Langlands.Representation.Archimedean.ContinuousFiniteVectorsGKModule
import Langlands.Representation.Archimedean.IsometryEigenspaces
import Langlands.Shimura.Unitary.HarrisBallRotation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.NumberTheory.Real.Irrational

/-! # Compact-finite vectors on the weighted ball polynomial space -/

noncomputable section

open Matrix MeasureTheory Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.Shimura

theorem exists_unit_phase_injective_pow :
    ∃ u : ℂ, ‖u‖ = 1 ∧ Function.Injective (fun n : ℕ => u ^ n) := by
  let c := Circle.exp (2 * Real.pi * Real.sqrt 2)
  refine ⟨c, Circle.norm_coe c, ?_⟩
  intro m n h
  have he : c ^ m = c ^ n := Subtype.ext (by simpa only [Circle.coe_pow] using h)
  change Circle.exp (2 * Real.pi * Real.sqrt 2) ^ m =
    Circle.exp (2 * Real.pi * Real.sqrt 2) ^ n at he
  rw [← Circle.exp_nsmul, ← Circle.exp_nsmul] at he
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp he
  rw [nsmul_eq_mul, nsmul_eq_mul] at hk
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hratio : ((m : ℝ) - n) * Real.sqrt 2 = k := by
    apply mul_left_cancel₀ hpi
    linear_combination hk
  by_contra hmn
  have hd : (m : ℤ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
  apply (irrational_iff_ne_rational _).mp irrational_sqrt_two k ((m : ℤ) - n) hd
  rw [eq_div_iff (by exact_mod_cast hd)]
  push_cast
  exact mul_comm _ _ |>.trans hratio

variable {r : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "V" => (Fin r → ℂ)
local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "L²" => Lp F 2 (ballMeasure r)

/-- Irreducibility of the coefficient space under the compact stabilizer. -/
def BallLeviAction.IsIrreducibleOnStabilizer (τ : BallLeviAction r F) : Prop :=
  ∀ S : Submodule ℂ F, (∀ a ∈ ballStabilizerSet r, ∀ v ∈ S, τ.toFun a v ∈ S) →
    S = ⊥ ∨ S = ⊤

theorem BallLeviAction.exists_scalar_phase [FiniteDimensional ℂ F] [Nontrivial F]
    (τ : BallLeviAction r F) (hτ : τ.IsIrreducibleOnStabilizer) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ η : ℂ, ‖η‖ = 1 ∧ τ.toFun (ballPhaseMatrix r u) = η • 1 := by
  let T : Module.End ℂ F := (τ.toFun (ballPhaseMatrix r u)).toLinearMap
  let hc := ballPhaseMatrix_mem_ballStabilizerSet (r := r) hu
  obtain ⟨η, hη⟩ := T.exists_eigenvalue
  have htop : T.eigenspace η = ⊤ := (hτ (T.eigenspace η) (by
    intro a ha v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change τ.toFun (ballPhaseMatrix r u) v = η • v at hv
    change τ.toFun (ballPhaseMatrix r u) (τ.toFun a v) = η • τ.toFun a v
    have hcl := ballStabilizerSet_subset_complexLeviSet hc
    have hal := ballStabilizerSet_subset_complexLeviSet ha
    rw [← mul_apply_eq_comp, ← τ.map_mul hcl hal,
      (ballPhaseMatrix_commute ha u).eq, τ.map_mul hal hcl, mul_apply_eq_comp,
      hv, map_smul])).resolve_left hη
  have hscalar (v : F) : τ.toFun (ballPhaseMatrix r u) v = η • v :=
    Module.End.mem_eigenspace_iff.mp (show v ∈ T.eigenspace η by rw [htop]; trivial)
  refine ⟨η, ?_, ContinuousLinearMap.ext (fun v => by simpa using hscalar v)⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have h := τ.norm_map hc v
  rw [hscalar, norm_smul] at h
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) (h.trans (one_mul ‖v‖).symm)

variable (W : BallSectionWeight r F)

local notation "P" => ballPolynomialSpace W

theorem ballHomogeneousDegree_le_ballPolynomialSpace (n : ℕ) :
    ballHomogeneousDegree W n ≤ P := by
  rw [← topologicalClosure_iSup_ballHomogeneousDegree]
  exact (le_iSup (ballHomogeneousDegree W) n).trans (Submodule.le_topologicalClosure _)

/-- The homogeneous degree subspace inside the closed polynomial space. -/
def ballPolynomialDegree (n : ℕ) : Submodule ℂ P :=
  (ballHomogeneousDegree W n).comap (ballPolynomialSpace W).subtype

theorem map_ballPolynomialDegree (n : ℕ) :
    (ballPolynomialDegree W n).map (ballPolynomialSpace W).subtype =
      ballHomogeneousDegree W n := by
  rw [ballPolynomialDegree, Submodule.map_comap_subtype,
    inf_eq_right.mpr (ballHomogeneousDegree_le_ballPolynomialSpace W n)]

instance instFiniteDimensionalBallPolynomialDegree [FiniteDimensional ℂ F] (n : ℕ) :
    FiniteDimensional ℂ (ballPolynomialDegree W n) :=
  Module.Finite.equiv
    (Submodule.comapSubtypeEquivOfLe (ballHomogeneousDegree_le_ballPolynomialSpace W n)).symm

theorem topologicalClosure_iSup_ballPolynomialDegree :
    (⨆ n, ballPolynomialDegree W n).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  change φ ∈ closure (↑(⨆ n, ballPolynomialDegree W n) : Set P)
  rw [closure_subtype]
  change φ.val ∈ closure (↑((⨆ n, ballPolynomialDegree W n).map
    (ballPolynomialSpace W).subtype) : Set L²)
  rw [Submodule.map_iSup, ← Submodule.topologicalClosure_coe]
  simp_rw [map_ballPolynomialDegree]
  rw [topologicalClosure_iSup_ballHomogeneousDegree]
  exact φ.property

section Stabilizer

variable {K : Type*} [Group K]

private theorem compact_preserves (m : K →* A) (hm : ∀ k, m k ∈ ballStabilizerSet r)
    (k : K) : star (m k) * signatureMatrix (r + 1) r * m k = signatureMatrix (r + 1) r :=
  (hm k).1

/-- The weighted polynomial representation along a homomorphism into the stabilizer. -/
abbrev ballStabilizerPolynomialAction (τ : BallLeviAction r F) (hτ : τ.IsRegular)
    (hW : ∀ z : V, W.toFun z = τ.toFun (ballLeviTrivialization z))
    (m : K →* A) (hm : ∀ k, m k ∈ ballStabilizerSet r) : K →* (P →L[ℂ] P) :=
  ballPolynomialAction τ W hτ hW m (compact_preserves m hm)

private theorem action_apply_eq_of_matrix_eq
    (τ : BallLeviAction r F) (hτ : τ.IsRegular)
    (hW : ∀ z : V, W.toFun z = τ.toFun (ballLeviTrivialization z))
    (m : K →* A) (hm : ∀ k, m k ∈ ballStabilizerSet r) {k : K} {a : A}
    (ha : star a * signatureMatrix (r + 1) r * a = signatureMatrix (r + 1) r)
    (hk : m k = a) (φ : P) :
    (ballStabilizerPolynomialAction W τ hτ hW m hm k φ : L²) =
      ballInducedOperator τ.stabilizerAction ha φ := by
  subst a
  rfl

private def stabilizerIsometry (τ : BallLeviAction r F) (hτ : τ.IsRegular)
    (hW : ∀ z : V, W.toFun z = τ.toFun (ballLeviTrivialization z))
    (m : K →* A) (hm : ∀ k, m k ∈ ballStabilizerSet r) (k : K) : P →ₗᵢ[ℂ] P := by
  let f : P →L[ℂ] P := ballStabilizerPolynomialAction W τ hτ hW m hm k
  have hf : ∀ φ : P, ‖f φ‖ = ‖φ‖ :=
    norm_ballPolynomialAction_apply τ W hτ hW m (compact_preserves m hm) k
  refine ⟨f.toLinearMap, fun φ => ?_⟩
  rw [ContinuousLinearMap.coe_coe]
  exact hf φ

private theorem action_phase_apply (τ : BallLeviAction r F) (hτ : τ.IsRegular)
    (hW : ∀ z : V, W.toFun z = τ.toFun (ballLeviTrivialization z))
    (m : K →* A) (hm : ∀ k, m k ∈ ballStabilizerSet r)
    {k₀ : K} {u η : ℂ} (hu : ‖u‖ = 1) (hk₀ : m k₀ = ballPhaseMatrix r u)
    (hη : τ.toFun (ballPhaseMatrix r u) = η • 1)
    (n : ℕ) (φ : P) (hφ : φ ∈ ballPolynomialDegree W n) :
    ballStabilizerPolynomialAction W τ hτ hW m hm k₀ φ = (η * u ^ n) • φ := by
  apply Subtype.ext
  rw [action_apply_eq_of_matrix_eq W τ hτ hW m hm (ballPhaseMatrix_preserves hu) hk₀]
  exact ballInducedOperator_phase_homogeneous τ W hW hu hη hφ

/-- If the phase has distinct powers and acts by a nonzero scalar on the
coefficient space, each homogeneous degree is an eigenspace of the compact action. -/
theorem ballPolynomialDegree_eq_eigenspace [FiniteDimensional ℂ F]
    (τ : BallLeviAction r F) (hτ : τ.IsRegular)
    (hW : ∀ z : V, W.toFun z = τ.toFun (ballLeviTrivialization z))
    (m : K →* A) (hm : ∀ k, m k ∈ ballStabilizerSet r)
    {k₀ : K} {u η : ℂ} (hu : ‖u‖ = 1) (hk₀ : m k₀ = ballPhaseMatrix r u)
    (hη : τ.toFun (ballPhaseMatrix r u) = η • 1) (hpow : Function.Injective (fun n : ℕ => u ^ n))
    (hη₀ : η ≠ 0) (n : ℕ) :
    ballPolynomialDegree W n =
      Module.End.eigenspace (ballStabilizerPolynomialAction W τ hτ hW m hm k₀).toLinearMap (η * u ^ n) := by
  let U := stabilizerIsometry W τ hτ hW m hm k₀
  have hU (j : ℕ) (φ : P) (hφ : φ ∈ ballPolynomialDegree W j) :
      U φ = (η * u ^ j) • φ := action_phase_apply W τ hτ hW m hm hu hk₀ hη j φ hφ
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  ext φ
  rw [Module.End.mem_eigenspace_iff]
  exact ⟨hU n φ, mem_of_isometry_apply_eq_smul (ballPolynomialDegree W) U
    (fun j => η * u ^ j) hU (fun j => mul_ne_zero hη₀ (pow_ne_zero j hu₀))
    (topologicalClosure_iSup_ballPolynomialDegree W) (fun _ _ h => hpow (mul_left_cancel₀ hη₀ h))
    n⟩

private theorem action_phase_commutes (τ : BallLeviAction r F) (hτ : τ.IsRegular)
    (hW : ∀ z : V, W.toFun z = τ.toFun (ballLeviTrivialization z))
    (m : K →* A) (hm : ∀ k, m k ∈ ballStabilizerSet r) {k₀ : K} {u : ℂ}
    (hk₀ : m k₀ = ballPhaseMatrix r u) (k : K) (φ : P) :
    let π := ballStabilizerPolynomialAction W τ hτ hW m hm
    π k₀ (π k φ) = π k (π k₀ φ) := by
  intro π
  calc
    π k₀ (π k φ) = π (k₀ * k) φ := by rw [map_mul, mul_apply_eq_comp]
    _ = π (k * k₀) φ := ?_
    _ = π k (π k₀ φ) := by rw [map_mul, mul_apply_eq_comp]
  have hmat : m (k₀ * k) = m (k * k₀) := by
    rw [map_mul, map_mul, hk₀]
    exact (ballPhaseMatrix_commute (hm k) u).eq
  apply Subtype.ext
  exact action_apply_eq_of_matrix_eq W τ hτ hW m hm (hm (k * k₀)).1 hmat φ

/-- The compact-finite submodule is the algebraic sum of the homogeneous degrees. -/
theorem continuousFinite_ballPolynomialAction [FiniteDimensional ℂ F]
    (τ : BallLeviAction r F) (hτ : τ.IsRegular)
    (hW : ∀ z : V, W.toFun z = τ.toFun (ballLeviTrivialization z))
    (m : K →* A) (hm : ∀ k, m k ∈ ballStabilizerSet r)
    {k₀ : K} {u η : ℂ} (hu : ‖u‖ = 1) (hk₀ : m k₀ = ballPhaseMatrix r u)
    (hη : τ.toFun (ballPhaseMatrix r u) = η • 1) (hpow : Function.Injective (fun n : ℕ => u ^ n))
    (hη₀ : η ≠ 0) :
    (continuousFinite (ballStabilizerPolynomialAction W τ hτ hW m hm)).toSubmodule =
      ⨆ n, ballPolynomialDegree W n := by
  let π := ballStabilizerPolynomialAction W τ hτ hW m hm
  let ρ := ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π
  let U := stabilizerIsometry W τ hτ hW m hm k₀
  have hU (j : ℕ) (φ : P) (hφ : φ ∈ ballPolynomialDegree W j) :
      U φ = (η * u ^ j) • φ := action_phase_apply W τ hτ hW m hm hu hk₀ hη j φ hφ
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  apply le_antisymm
  · intro φ hφ
    let S := FiniteVectors.orbitSpan ρ φ
    let : FiniteDimensional ℂ S := hφ
    exact mem_iSup_of_finiteDimensional_isometry_invariant (ballPolynomialDegree W) U
      (fun j => η * u ^ j) hU (fun j => mul_ne_zero hη₀ (pow_ne_zero j hu₀))
      (topologicalClosure_iSup_ballPolynomialDegree W) (fun _ _ h => hpow (mul_left_cancel₀ hη₀ h))
      S (fun _ hw => (FiniteVectors.orbitSubrepresentation ρ φ).apply_mem_toSubmodule k₀ hw)
      (FiniteVectors.self_mem_orbitSpan ρ φ)
  · refine iSup_le fun n => ?_
    let S : Subrepresentation ρ :=
      { toSubmodule := ballPolynomialDegree W n
        apply_mem_toSubmodule := by
          intro k φ hφ
          change π k φ ∈ ballPolynomialDegree W n
          rw [ballPolynomialDegree_eq_eigenspace W τ hτ hW m hm hu hk₀ hη hpow hη₀,
            Module.End.mem_eigenspace_iff]
          change π k₀ (π k φ) = (η * u ^ n) • π k φ
          rw [action_phase_commutes W τ hτ hW m hm hk₀ k φ,
            action_phase_apply W τ hτ hW m hm hu hk₀ hη n φ hφ, map_smul] }
    intro φ hφ
    exact FiniteVectors.isFiniteVector_of_mem ρ S hφ

end Stabilizer

end Langlands.Shimura
