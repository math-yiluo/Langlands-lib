import Langlands.Endoscopy.Real.ProductRealRotationInvolution
import Langlands.Geometry.Manifold.LinearLieGroup.FiniteDimensionalUnitHomSmooth
import Langlands.Representation.RealReductive.ExponentialChartDifferential
import Langlands.Representation.RealReductive.GlobalCharacterTraceClass

/-! # Automatic regularity for continuous marking actions -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open MeasureTheory RealReductive RealReductive.RealReductiveGroup LinearLieGroup Geometry.Manifold
open scoped RealReductive ContDiff Manifold
attribute [local instance 100] LieRing.ofAssociativeRing
open private Langlands.RealReductive.contMDiff_from_realization from
  Langlands.Representation.RealReductive.GlobalCharacterTraceClass

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
local notation "Imod" => 𝓘(ℝ, R.lieAlgebra)

/-- The differential at the identity in exponential coordinates. -/
def groupDifferential (f : G → G) : R.lieAlgebra →L[ℝ] R.lieAlgebra := mfderiv Imod Imod f 1

theorem smoothMap_of_continuous (σ : G →* G) (hc : Continuous σ) : SmoothMap R σ := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let := R.t2Space
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  have h := finiteDimensionalUnitHomSmooth R.lieAlgebra G A (Measure.haar : Measure G)
    (R.toUnits.comp σ) (R.isEmbedding.continuous.comp hc)
  exact Langlands.RealReductive.contMDiff_from_realization R (p := σ) (Units.contMDiff_val.comp h)

private theorem groupDifferential_comp {f g : G → G} (hf : SmoothMap R f) (hg : SmoothMap R g)
    (hg1 : g 1 = 1) : groupDifferential R (f ∘ g) =
      (groupDifferential R f).comp (groupDifferential R g) := by
  have h : (mfderiv Imod Imod (f ∘ g) 1 : R.lieAlgebra →L[ℝ] R.lieAlgebra) =
      (mfderiv Imod Imod f (g 1) : R.lieAlgebra →L[ℝ] R.lieAlgebra).comp (mfderiv Imod Imod g 1) :=
    mfderiv_comp (I := Imod) (I' := Imod) (I'' := Imod) (1 : G)
      (ContMDiff.mdifferentiableAt hf (by simp)) (ContMDiff.mdifferentiableAt hg (by simp))
  rw [hg1] at h
  exact h

variable {σ : G →* G} (hc : Continuous σ)

include hc in
theorem groupDifferential_adjoint (g : G) (X : R.lieAlgebra) :
    groupDifferential R σ (R.adjoint g X) = R.adjoint (σ g) (groupDifferential R σ X) := by
  let c (a b : G) := a * b * a⁻¹
  have hsm (a : G) : SmoothMap R (c a) :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hσ := smoothMap_of_continuous R σ hc
  have he : σ ∘ c g = c (σ g) ∘ σ := funext fun x => by simp [c]
  have h := congrArg (groupDifferential R) he
  rw [groupDifferential_comp R hσ (hsm g) (by simp [c]),
    groupDifferential_comp R (hsm _) hσ (map_one _)] at h
  rw [← R.groupTangentConjugation_eq_adjoint,← R.groupTangentConjugation_eq_adjoint]
  exact DFunLike.congr_fun h X

include hc in
theorem groupDifferential_involutive (hi : Function.Involutive σ) :
    Function.Involutive (groupDifferential R σ) := by
  have hσ := smoothMap_of_continuous R σ hc
  have h := groupDifferential_comp R hσ hσ (map_one _)
  rw [show σ ∘ σ = id from funext hi] at h
  have hid : groupDifferential R id = ContinuousLinearMap.id ℝ R.lieAlgebra := by
    rw [groupDifferential,mfderiv_id]
    rfl
  rw [hid] at h
  exact fun X => DFunLike.congr_fun h.symm X

include hc in
theorem weylDiscriminant_involutive (hi : Function.Involutive σ) (g : G) :
    R.weylDiscriminant (σ g) = R.weylDiscriminant g := by
  let D := groupDifferential R σ
  have hD := groupDifferential_involutive R hc hi
  let L : R.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra :=
    { D.toLinearMap with invFun := D, left_inv := hD, right_inv := hD }
  have he : (R.adjoint (σ g)).toLinearMap = L.conj (R.adjoint g).toLinearMap := by
    apply LinearMap.ext
    intro X
    rw [LinearEquiv.conj_apply_apply]
    change R.adjoint (σ g) X = groupDifferential R σ (R.adjoint g (groupDifferential R σ X))
    rw [groupDifferential_adjoint R hc,hD X]
  rw [weylDiscriminant,weylDiscriminant,weylDiscriminantCoefficients,
    weylDiscriminantCoefficients,he,LinearEquiv.charpoly_conj]

variable {R} {s : Shape} {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
  {F : Frame R 𝔥 P s} {m : ℕ} {hn : s.NO = 2 * (m + 1)} {z : PairSigns m}
  {α : ℤˣ →* MulAut G}

theorem Frame.MarkingAction.of_continuous (h : Continuous (α (-1) : G → G))
    (hp : F.PreservesMarking hn z (α (-1))) : F.MarkingAction hn z α := by
  let θ := (α (-1)).toMonoidHom
  have hi : Function.Involutive θ := by
    intro g
    change (α (-1) * α (-1)) g = g
    rw [← map_mul,neg_mul_neg,one_mul,map_one,MulAut.one_apply]
  refine ⟨h,smoothMap_of_continuous R θ h,fun g hg => ?_,hp⟩
  change R.weylDiscriminant (θ g) ≠ 0
  rw [weylDiscriminant_involutive R (σ := θ) h hi]
  exact hg

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
