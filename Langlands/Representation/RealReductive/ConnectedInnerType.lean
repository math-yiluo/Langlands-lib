import Langlands.Representation.RealReductive.AdjointExponential
import Langlands.Representation.RealReductive.IdentityComponentDerivedCenter
import Langlands.Representation.RealReductive.InnerTypeLieCenterProof

/-! # Inner type on the identity component -/

noncomputable section

open scoped TensorProduct Matrix.Norms.Operator

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

/-- The complex adjoint representation with values in units of the endomorphism algebra. -/
def complexAdjointUnits : G →* (Module.End ℂ R.complexLieAlgebra)ˣ :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ R.complexLieAlgebra).symm.toMonoidHom.comp
    (lieEquivToLinearEquivHom.comp R.complexAdjoint)

/-- On an exponential, the complex adjoint representation is the exponential of the
complexified Lie adjoint. -/
theorem complexAdjointUnits_exp (X : R.lieAlgebra) :
    (R.complexAdjointUnits (R.exp X) : Module.End ℂ R.complexLieAlgebra) =
      expAd R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] X) := by
  let : IsTopologicalRing (R.lieAlgebra →L[ℝ] R.lieAlgebra) :=
    @NonUnitalSeminormedRing.toIsTopologicalRing _
      (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := ↥R.lieAlgebra)).toNonUnitalSeminormedRing
  let : NormedAlgebra ℚ (R.lieAlgebra →L[ℝ] R.lieAlgebra) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  let b := Module.finBasis ℂ R.complexLieAlgebra
  let e := LinearMap.toMatrixAlgEquiv b
  let g : (R.lieAlgebra →L[ℝ] R.lieAlgebra) →ₐ[ℝ] Module.End ℝ R.lieAlgebra :=
    { ContinuousLinearMap.toLinearMapRingHom with commutes' := fun _ => rfl }
  let f := (e.toAlgHom.restrictScalars ℝ).comp
    ((Module.End.baseChangeHom ℝ ℂ R.lieAlgebra).comp g)
  have hD : f (R.continuousAd X) = e (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] X)) := by
    apply congrArg e
    refine TensorProduct.AlgebraTensorModule.ext fun a Y => ?_
    change (R.continuousAd X).toLinearMap.baseChange ℂ (a ⊗ₜ[ℝ] Y) =
      ⁅(1 : ℂ) ⊗ₜ[ℝ] X, a ⊗ₜ[ℝ] Y⁆
    rw [LinearMap.baseChange_tmul, LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
    rfl
  have hExp : f (NormedSpace.exp (R.continuousAd X)) =
      e (R.complexAdjointUnits (R.exp X) : Module.End ℂ R.complexLieAlgebra) := by
    apply congrArg e
    refine TensorProduct.AlgebraTensorModule.ext fun a Y => ?_
    change (NormedSpace.exp (R.continuousAd X)).toLinearMap.baseChange ℂ (a ⊗ₜ[ℝ] Y) =
      R.complexAdjoint (R.exp X) (a ⊗ₜ[ℝ] Y)
    rw [LinearMap.baseChange_tmul, complexAdjoint_tmul, R.adjoint_exp_apply]
    rfl
  apply e.injective
  change e _ = LinearMap.toMatrix b b _
  have hf : Continuous f.toRingHom := f.toLinearMap.continuous_of_finiteDimensional
  have hmap := NormedSpace.map_exp f.toRingHom hf (R.continuousAd X)
  change f (NormedSpace.exp (R.continuousAd X)) = NormedSpace.exp (f (R.continuousAd X)) at hmap
  rw [← hExp, toMatrix_expAd, hmap, hD]
  rfl

/-- The complex adjoint of each element of the identity component lies in the adjoint group of
the complexified Lie algebra. -/
theorem complexAdjointUnits_mem_innerAutomorphismGroup_of_mem_connectedComponentOfOne
    {g : G} (hg : g ∈ Subgroup.connectedComponentOfOne G) :
    R.complexAdjointUnits g ∈ innerAutomorphismGroup R.complexLieAlgebra := by
  let I := innerAutomorphismGroup R.complexLieAlgebra
  change g ∈ I.comap R.complexAdjointUnits
  refine (Subgroup.closure_le _).2 ?_ (R.connectedComponentOfOne_le_closure_range_exp hg)
  rintro _ ⟨X, rfl⟩
  exact Subgroup.subset_closure ⟨(1 : ℂ) ⊗ₜ[ℝ] X, R.complexAdjointUnits_exp X⟩

/-- Every connected linear real reductive group is of inner type. -/
theorem isInnerType_of_connectedSpace [ConnectedSpace G] : R.IsInnerType := by
  intro g
  apply R.complexAdjointUnits_mem_innerAutomorphismGroup_of_mem_connectedComponentOfOne
  change g ∈ connectedComponent (1 : G)
  simp

end Langlands.RealReductive.RealReductiveGroup
