import Langlands.Stabilization.Singular.SingularPairing

/-! # Parameters for the nonarchimedean local cohomology kernel -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Singular
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.LocalDuality Endoscopy.TwistedConjugacy
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u

section
variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {I G : GroupScheme (Spec (CommRingCat.of F))}
  (hI : IsConnectedReductive I) (hG : IsConnectedReductive G) (i : I ⟶ G)

/-- Pull back an invariant character along the map of fundamental groups. -/
def localCentrePullback : fixedDual (fundamentalGroupGalois F G K hG) →*
    fixedDual (fundamentalGroupGalois F I K hI) :=
  fixedDualPullback
    { toLinearMap := fundamentalGroupMap F K I G hI hG i
      isIntertwining' := fun σ => LinearMap.ext <|
        (algebraicFundamentalGroupMap F K I G hI hG (chosenChoice F I hI)
          (chosenChoice F G hG) i).2.2.1 σ }

/-- The component group modulo the image of the ambient fixed dual centre. -/
abbrev LocalParameterQuotient :=
  Components (fundamentalGroupGalois F I K hI) ⧸
    ((component _).comp (localCentrePullback F K hI hG i)).range

/-- Class of a fixed representative in the local cokernel. -/
def localParameterClass : fixedDual (fundamentalGroupGalois F I K hI) →*
    LocalParameterQuotient F K hI hG i :=
  (QuotientGroup.mk' _).comp (component _)

/-- The pointed kernel of locally constant first cohomology. -/
abbrev LocalPointedKernel := {x : SchemeH1 F K I // (schemeH1Map F K i x).val = neutral _ _}
end

/-- The singular pairing realizes the duality between the local parameter
cokernel and the kernel on torsion coinvariants, with the latter computed
by the pointed cohomology kernel. -/
def LocalKernelParameterStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    (I G : GroupScheme (Spec (CommRingCat.of F)))
    (hI : IsConnectedReductive I) (hG : IsConnectedReductive G) (i : I ⟶ G),
    let A := (reductiveClassesMap F K hI hG i).ker
    let R := LocalParameterQuotient F K hI hG i
    let q := localParameterClass F K hI hG i
    Finite A ∧ Finite R ∧ Function.Surjective q ∧
    (∀ z x, singularPairing F K I hI (localCentrePullback F K hI hG i z) x =
      singularPairing F K G hG z (schemeH1Map F K i x)) ∧
    (∃! d : LocalPointedKernel F K i ≃ A, ∀ x, HasReductiveInvariant F K I hI x.val (d x).val) ∧
    ∀ d : LocalPointedKernel F K i ≃ A, (∀ x, HasReductiveInvariant F K I hI x.val (d x).val) →
      ∃! e : R ≃* (A →* ℂˣ), ∀ κ x, e (q κ) (d x) = singularPairing F K I hI κ x.val

end Langlands.Stabilization.Singular
