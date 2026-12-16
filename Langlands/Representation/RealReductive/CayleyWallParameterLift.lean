import Langlands.Representation.RealReductive.CayleyWallConstituent
import Langlands.Representation.RealReductive.ConnectedDiscreteSeriesParameter

/-! # Lifting a discrete-series parameter to the inverse Cayley wall -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped Classical
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
open private rootPairing_self_pos from Langlands.Representation.RealReductive.CompactCartanRhoDominance
universe u v w
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}

namespace RealCartanRootTriple
variable {α : h →ₗ[ℝ] ℂ} (C : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
local notation "k" => C.inverseCayleyCartan (And.left hh)
local notation "b" => C.inverseCayleyRoot (And.left hh)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "N" => C.inverseCayleyNormal (And.left hh)
local notation "T" => C.inverseCayleyTangent (And.left hh)
local notation "E" => C.wallLeviCartanEquiv hh hα ht Q hQ
local notation "L" => C.wallLeviForm hh Q hQ
local notation "hB" => Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ

/-- Extend a Levi form by zero on the compact normal of the Cayley chart. -/
def wallParameterLift : (B →ₗ[ℝ] ℂ) →ₗ[ℂ] (k →ₗ[ℝ] ℂ) where
  toFun p := p.comp ((E).symm.toLinearMap.comp
    ((LinearMap.fst ℝ _ ℝ).comp (C.compactWallChart hh).symm.toLinearMap))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

local notation "J" => C.wallParameterLift hh hα ht Q hQ

theorem wallParameterLift_apply (p : B →ₗ[ℝ] ℂ) (z : rankOneRootKernel α) (r : ℝ) :
    J p (T z + r • N) = p ((E).symm z) := by
  change p ((E).symm ((C.compactWallChart hh).symm (C.compactWallChart hh (z,r))).1) = _
  rw [LinearEquiv.symm_apply_apply]

theorem wallParameterLift_normal (p : B →ₗ[ℝ] ℂ) : J p N = 0 := by
  have e := C.wallParameterLift_apply hh hα ht Q hQ p 0 1
  rw [map_zero (T), zero_add, one_smul] at e
  exact e.trans (map_zero (p.comp (E).symm.toLinearMap))

theorem wallLeviForm_wallParameterLift (p : B →ₗ[ℝ] ℂ) : L (J p) = p := by
  ext X
  rw [C.wallLeviForm_apply hh hα ht]
  simpa using C.wallParameterLift_apply hh hα ht Q hQ p (E X) 0

theorem wallParameterLift_wallLeviForm {lam : k →ₗ[ℝ] ℂ} (hz : lam N = 0) : J (L lam) = lam :=
  C.wallLeviForm_injOn hh hα ht Q hQ (C.wallParameterLift_normal hh hα ht Q hQ _) hz
    (C.wallLeviForm_wallParameterLift hh hα ht Q hQ _)

theorem rootPairing_wallParameterLift (p : B →ₗ[ℝ] ℂ) : R.rootPairing k (J p) b = 0 := by
  have hb : R.IsRoot k b := (C.inverseCayleyRoot_isNoncompact hh).1.1.1
  have he := R.compactCartanCorootEvaluation_eq_im_generator b (J p)
  rw [C.corootGenerator_inverseCayleyRoot hh ht, C.wallParameterLift_normal,
    Complex.zero_im, R.compactCartanCorootEvaluation_apply] at he
  exact (mul_eq_zero.mp he).resolve_left (div_ne_zero (by norm_num) (rootPairing_self_pos R ht hb).ne')

variable [MeasurableSpace G] [BorelSpace G]
  (μ : Measure Q.zeroLevi.zeroGroup) {δ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup}

omit [BorelSpace G] in
theorem wallParameterLift_regular_on_orthogonal {p : B →ₗ[ℝ] ℂ}
    (hp : Q.zeroLevi.HasConnectedDiscreteSeriesParameter Q.zeroLevi_zeroGroup_eq_top μ δ B p) :
    ∀ γ : k →ₗ[ℝ] ℂ, R.IsRoot k γ → γ N = 0 → R.rootPairing k (J p) γ ≠ 0 := by
  apply (C.isRegularParameter_wallLeviForm_iff hh hα ht Q hQ).mp
  rw [C.wallLeviForm_wallParameterLift]
  exact Q.zeroLevi.isRegularParameter_of_connectedDiscreteSeriesParameter
    Q.zeroLevi_zeroGroup_eq_top μ hB hp

include ht hα in
/-- Every inducing discrete series gives a form singular on the transformed
root and regular on the roots orthogonal to it. -/
theorem exists_wallParameterLift [μ.IsHaarMeasure] (hd : Q.zeroLevi.IsIrreducibleDiscreteSeries δ) :
    ∃ lam : k →ₗ[ℝ] ℂ, lam N = 0 ∧ R.rootPairing k lam b = 0 ∧
      Q.zeroLevi.HasConnectedDiscreteSeriesParameter Q.zeroLevi_zeroGroup_eq_top μ δ B (L lam) ∧
      ∀ γ : k →ₗ[ℝ] ℂ, R.IsRoot k γ → γ N = 0 → R.rootPairing k lam γ ≠ 0 := by
  obtain ⟨p,hp⟩ := Q.zeroLevi.exists_connectedDiscreteSeriesParameter
    Q.zeroLevi_zeroGroup_eq_top μ hB hd
  refine ⟨J p, C.wallParameterLift_normal hh hα ht Q hQ p,
    C.rootPairing_wallParameterLift hh hα ht Q hQ p, ?_,
    C.wallParameterLift_regular_on_orthogonal hh hα ht Q hQ μ hp⟩
  rw [C.wallLeviForm_wallParameterLift]
  exact hp

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
