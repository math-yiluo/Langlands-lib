import Langlands.Representation.Archimedean.HarishChandraRegularCharacter
import Langlands.BaseChange.WeylDiscriminantTopology
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # The topology and central-translation stability of the Harish-Chandra regular set -/

noncomputable section

open Langlands.Geometry.Manifold
open scoped ContDiff Manifold Bundle

set_option autoImplicit false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

omit [LieGroup I ∞ G] in
theorem groupTangentConjugation_center_mul (z : Subgroup.center G) (g : G) :
    groupTangentConjugation I ((z : G) * g) = groupTangentConjugation I g := by
  have hz : ∀ x : G, (z : G) * x = x * (z : G) := fun x =>
    (Subgroup.mem_center_iff.mp z.property x).symm
  unfold groupTangentConjugation
  congr 1
  funext x
  calc
    ((z : G) * g) * x * ((z : G) * g)⁻¹ = (z : G) * (g * x * g⁻¹) * (z : G)⁻¹ := by
      simp only [mul_inv_rev, mul_assoc]
    _ = _ := by rw [hz, mul_assoc, mul_inv_cancel, mul_one]

omit [LieGroup I ∞ G] in
/-- Central multiplication preserves the multiplicity defining regularity. -/
@[simp]
theorem isHarishChandraRegular_center_mul (z : Subgroup.center G) (g : G) :
    IsHarishChandraRegular I ((z : G) * g) ↔ IsHarishChandraRegular I g := by
  unfold IsHarishChandraRegular adjointGeneralizedFixedDimension
  rw [groupTangentConjugation_center_mul I z g]

/-- The derivative at the identity of conjugation depends continuously on the conjugator. -/
theorem continuous_tangentConjugation :
    Continuous (fun g : G => groupTangentConjugation I g) := by
  have : IsManifold I 1 G := IsManifold.of_le (n := ∞) (by simp)
  rw [continuous_iff_continuousAt]
  intro g₀
  let C (x h : G) : G := x * h * x⁻¹
  have hf : ContMDiffAt (I.prod I) I ∞ (Function.uncurry C) (g₀, 1) :=
    ((contMDiff_fst.mul contMDiff_snd).mul contMDiff_fst.inv).contMDiffAt
  have h := ContMDiffAt.mfderiv (m := 0) C (fun _ : G => (1 : G))
    hf contMDiffAt_const (by simp)
  let e := trivializationAt E (TangentSpace I (M := G)) (1 : G)
  have he : (1 : G) ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (1 : G)
  let A : E →L[ℝ] E := e.continuousLinearMapAt ℝ (1 : G)
  let B : E →L[ℝ] E := e.symmL ℝ (1 : G)
  have hcoords : ∀ (c : G → G), c = (fun _ => (1 : G)) →
      ∀ ϕ : (∀ x : G, TangentSpace I (1 : G) →L[ℝ] TangentSpace I (c x)),
        inTangentCoordinates I I (fun _ => (1 : G)) c ϕ g₀ =
          fun x => A.comp ((ϕ x : E →L[ℝ] E).comp B) := by
    intro c hc ϕ
    subst hc
    rfl
  have hc : ContinuousAt (fun x : G => A.comp ((groupTangentConjugation I x).comp B)) g₀ := by
    have h' := h.continuousAt
    rw [hcoords (fun x => C x 1) (by funext x; simp [C])] at h'
    exact h'
  have hBA (v : E) : B (A v) = v := e.symmL_continuousLinearMapAt he v
  have heq : (fun x : G => groupTangentConjugation I x) =
      fun x => B.comp ((A.comp ((groupTangentConjugation I x).comp B)).comp A) := by
    funext x
    refine ContinuousLinearMap.ext fun v => ?_
    let D : E →L[ℝ] E := groupTangentConjugation I x
    change D v = B (A (D (B (A v))))
    exact (congrArg D (hBA v).symm).trans (hBA _).symm
  rw [heq]
  exact (continuous_const.clm_comp continuous_id).continuousAt.comp (hc.clm_comp continuousAt_const)

variable [FiniteDimensional ℝ E]

/-- The characteristic polynomial of `Ad(g) - 1`. -/
def shiftedAdjointCharpoly (g : G) : Polynomial ℝ :=
  ((groupTangentConjugation I g).toLinearMap - 1).charpoly

omit [LieGroup I ∞ G] in
/-- The multiplicity of `1` for the adjoint operator is the first nonzero degree of
its shifted characteristic polynomial. -/
theorem adjointGeneralizedFixedDimension_eq_natTrailingDegree (g : G) :
    adjointGeneralizedFixedDimension I g = (shiftedAdjointCharpoly I g).natTrailingDegree := by
  rw [adjointGeneralizedFixedDimension, Module.End.maxGenEigenspace_eq_maxGenEigenspace_zero,
    LinearMap.finrank_maxGenEigenspace_zero_eq, one_smul, shiftedAdjointCharpoly]

/-- Each coefficient of the shifted adjoint characteristic polynomial varies continuously. -/
theorem continuous_shiftedAdjointCharpoly_coeff (k : ℕ) :
    Continuous (fun g : G => (shiftedAdjointCharpoly I g).coeff k) := by
  let b := Module.finBasis ℝ E
  let D (g : G) : E →L[ℝ] E := groupTangentConjugation I g
  let A (g : G) : Module.End ℝ E := (D g).toLinearMap - 1
  have hA (g : G) : shiftedAdjointCharpoly I g = (LinearMap.toMatrix b b (A g)).charpoly :=
    (LinearMap.charpoly_toMatrix (A g) b).symm
  simp_rw [hA]
  apply (Langlands.BaseChange.continuous_matrix_charpoly_coeff k).comp
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp_rw [LinearMap.toMatrix_apply]
  have hD : Continuous D := continuous_tangentConjugation I (G := G)
  change Continuous (fun g : G => b.coord i (D g (b j) - b j))
  exact (b.coord i).continuous_of_finiteDimensional.comp
    ((hD.clm_apply continuous_const).sub continuous_const)

/-- The regular locus is the open set where the first coefficient that does not vanish
identically on the group is nonzero. -/
theorem isOpen_setOf_isHarishChandraRegular :
    IsOpen {g : G | IsHarishChandraRegular I g} := by
  classical
  have hex : ∃ n, ∃ g : G, adjointGeneralizedFixedDimension I g = n := ⟨_, 1, rfl⟩
  let m := Nat.find hex
  have hm : ∃ g : G, adjointGeneralizedFixedDimension I g = m := Nat.find_spec hex
  have hmin (g : G) : m ≤ adjointGeneralizedFixedDimension I g := Nat.find_min' hex ⟨g, rfl⟩
  have hset : {g : G | IsHarishChandraRegular I g} =
      {g : G | (shiftedAdjointCharpoly I g).coeff m ≠ 0} := by
    ext g
    change (∀ x : G, adjointGeneralizedFixedDimension I g ≤
      adjointGeneralizedFixedDimension I x) ↔ _
    constructor
    · intro hg
      obtain ⟨x, hx⟩ := hm
      have hd : adjointGeneralizedFixedDimension I g = m :=
        le_antisymm (hx ▸ hg x) (hmin g)
      rw [adjointGeneralizedFixedDimension_eq_natTrailingDegree I g] at hd
      rw [← hd]
      exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr (LinearMap.charpoly_monic _).ne_zero
    · intro hg x
      rw [adjointGeneralizedFixedDimension_eq_natTrailingDegree I g]
      exact (Polynomial.natTrailingDegree_le_of_ne_zero hg).trans (hmin x)
  rw [hset]
  exact isOpen_ne_fun (continuous_shiftedAdjointCharpoly_coeff I m) continuous_const

end Langlands.Archimedean
