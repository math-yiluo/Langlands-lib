import Langlands.Representation.Unitary.CompactIsometricAverage
import Langlands.Representation.Unitary.DiscretePartHilbertSum
import Langlands.Representation.Unitary.IrreducibleIntertwining
import Langlands.Representation.Unitary.UnitaryIsotypicHilbertSumStatement
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.RepresentationTheory.Irreducible

/-! # Schur orthogonality for a compact unitary action -/

noncomputable section

open MeasureTheory InnerProductSpace Langlands.Analysis
open scoped ComplexConjugate InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

variable {K E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (ρ : Representation ℂ K E) (hρ : ∀ k x, ‖ρ k x‖ = ‖x‖)
  (hcont : ∀ x, Continuous (fun k => ρ k x))

local notation "ν" => compactProbabilityHaar K

/-- The probability Haar average of the rank-one operator from the two orbits. -/
def compactRankOneIntertwiner (u v : E) : E →L[ℂ] E :=
  ∫ k, rankOne ℂ (ρ k v) (ρ k u) ∂ν

omit [CompleteSpace E] in
include hcont in
private theorem integrable_compactRankOne (u v : E) :
    Integrable (fun k => rankOne ℂ (ρ k v) (ρ k u)) ν := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  change Continuous fun k => ContinuousLinearMap.toSpanSingleton ℂ (ρ k v) ∘L innerSL ℂ (ρ k u)
  exact ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := E)).continuous.comp
    (hcont v)).clm_comp ((innerSL ℂ (E := E)).continuous.comp (hcont u))

omit [CompleteSpace E] in
include hcont in
private theorem compactRankOneIntertwiner_apply (u v x : E) :
    compactRankOneIntertwiner ρ u v x = ∫ k, ⟪ρ k u, x⟫_ℂ • ρ k v ∂ν := by
  rw [compactRankOneIntertwiner,
    ContinuousLinearMap.integral_apply (integrable_compactRankOne ρ hcont u v)]
  rfl

include hρ hcont in
private theorem compactRankOneIntertwiner_comm (u v : E) (a : K) (x : E) :
    compactRankOneIntertwiner ρ u v (ρ a x) = ρ a (compactRankOneIntertwiner ρ u v x) := by
  have hint : Integrable (fun k => ⟪ρ k u, x⟫_ℂ • ρ k v) ν :=
    (integrable_compactRankOne ρ hcont u v).apply_continuousLinearMap x
  rw [compactRankOneIntertwiner_apply ρ hcont, compactRankOneIntertwiner_apply ρ hcont,
    ← integral_mul_left_eq_self (fun k : K => ⟪ρ k u, ρ a x⟫_ℂ • ρ k v) a]
  change _ = isometricOperator ρ hρ a (∫ k, ⟪ρ k u, x⟫_ℂ • ρ k v ∂ν)
  rw [← (isometricOperator ρ hρ a).integral_comp_comm hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  have hinner (y z : E) : inner ℂ (ρ a y) (ρ a z) = inner ℂ y z :=
    (⟨ρ a, hρ a⟩ : E →ₗᵢ[ℂ] E).inner_map_map y z
  simp [map_mul, Module.End.mul_apply, hinner, isometricOperator_apply]

include hcont in
/-- Matrix entries of the average are integrals of products of coefficients. -/
theorem inner_compactRankOneIntertwiner (u v x y : E) :
    ⟪y, compactRankOneIntertwiner ρ u v x⟫_ℂ =
      ∫ k, ⟪ρ k u, x⟫_ℂ * ⟪y, ρ k v⟫_ℂ ∂ν := by
  have hint : Integrable (fun k => ⟪ρ k u, x⟫_ℂ • ρ k v) ν :=
    (integrable_compactRankOne ρ hcont u v).apply_continuousLinearMap x
  rw [compactRankOneIntertwiner_apply ρ hcont]
  change innerSL ℂ y (∫ k, ⟪ρ k u, x⟫_ℂ • ρ k v ∂ν) = _
  rw [← (innerSL ℂ y).integral_comp_comm hint]
  exact integral_congr_ae (Filter.Eventually.of_forall fun k => inner_smul_right _ _ _)

include hρ hcont in
/-- The rank-one average on a finite-dimensional irreducible unitary representation
is scalar, with scalar given by its trace divided by the dimension. -/
theorem compactRankOneIntertwiner_eq_smul_one [FiniteDimensional ℂ E] [ρ.IsIrreducible]
    (u v : E) : compactRankOneIntertwiner ρ u v =
      (⟪u, v⟫_ℂ / (Module.finrank ℂ E : ℂ)) • 1 := by
  let A := compactRankOneIntertwiner ρ u v
  let A' : ρ.IntertwiningMap ρ := A.toLinearMap.intertwiningMap_of_isIntertwiningMap ρ ρ
    (compactRankOneIntertwiner_comm ρ hρ hcont u v)
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 A'
  have hA : A = c • 1 := by
    ext1 x
    exact (congrArg (fun B : ρ.IntertwiningMap ρ => B x) hc).symm
  let tr : (E →L[ℂ] E) →L[ℂ] ℂ :=
    ((LinearMap.trace ℂ E).comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap
  have htr (T : E →L[ℂ] E) : tr T = LinearMap.trace ℂ E T.toLinearMap := rfl
  have htrace : c * (Module.finrank ℂ E : ℂ) = ⟪u, v⟫_ℂ := calc
    _ = tr (c • 1) := by simp [map_smul, htr, LinearMap.trace_one, smul_eq_mul]
    _ = tr A := congrArg tr hA.symm
    _ = ∫ k, tr (rankOne ℂ (ρ k v) (ρ k u)) ∂ν :=
      (tr.integral_comp_comm (integrable_compactRankOne ρ hcont u v)).symm
    _ = _ := by
      simp_rw [htr, trace_rankOne]
      have hi (k : K) : ⟪ρ k u, ρ k v⟫_ℂ = ⟪u, v⟫_ℂ :=
        (⟨ρ k, hρ k⟩ : E →ₗᵢ[ℂ] E).inner_map_map u v
      simp [hi]
  have : Nontrivial E := IsSimpleModule.nontrivial (MonoidAlgebra ℂ K) ρ.asModule
  have hd : (Module.finrank ℂ E : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := E)).ne'
  rw [← (eq_div_iff hd).mpr htrace]
  exact hA

include hρ hcont in
/-- Coefficients from inequivalent irreducible subrepresentations are orthogonal. -/
theorem integral_mul_inner_eq_zero_of_not_unitarilyEquivalent
    {P Q : Submodule ℂ E} (hP : IsIrreducibleSubrepresentation ρ P)
    (hQ : IsIrreducibleSubrepresentation ρ Q)
    (hne : ¬ UnitarilyEquivalentSubspaces (boundedAction ρ hρ) P Q hP.2.2.1)
    (u x : P) (v y : Q) : ∫ k, ⟪ρ k u, (x : E)⟫_ℂ * ⟪(y : E), ρ k v⟫_ℂ ∂ν = 0 := by
  by_contra h
  let B := compactRankOneIntertwiner ρ (u : E) (v : E)
  let B' := compactRankOneIntertwiner ρ (v : E) (u : E)
  have hadj (x' y' : E) : ⟪B x', y'⟫_ℂ = ⟪x', B' y'⟫_ℂ := by
    unfold B B'
    rw [← inner_conj_symm, inner_compactRankOneIntertwiner ρ hcont, ← integral_conj,
      inner_compactRankOneIntertwiner ρ hcont]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    dsimp only
    rw [map_mul, inner_conj_symm, inner_conj_symm, mul_comm]
  have hpair : ⟪B (x : E), (y : E)⟫_ℂ ≠ 0 := by
    intro hzero
    apply h
    rw [← inner_compactRankOneIntertwiner ρ hcont, ← inner_conj_symm]
    change conj ⟪B (x : E), (y : E)⟫_ℂ = 0
    simp [hzero]
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_inner_ne_zero ρ hρ hP hQ B B'
    (compactRankOneIntertwiner_comm ρ hρ hcont _ _)
    (compactRankOneIntertwiner_comm ρ hρ hcont _ _) hadj
    ⟨x, x.2, y, y.2, hpair⟩
  exact hne ⟨U, fun k z => hU k z ⟨ρ k z, hP.2.2.1 k z z.2⟩ rfl⟩

end Langlands.Archimedean
