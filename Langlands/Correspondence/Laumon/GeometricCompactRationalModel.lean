import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CompactCohomologyPointFiber
import Langlands.Correspondence.Laumon.CompactCohomologyGeometricFiber
import Langlands.Correspondence.Laumon.CompactSupportIntegralRationalization

/-!
# A rational cochain model for compactly supported cohomology on the geometric fibre
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open PadicAlgCl
open scoped AlgebraicGeometry.ProEtale CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [local instance 20000] Langlands.Cohomology.DivisibleSystem.moduleExtendScalars_additive

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] (E : FiniteIntermediateField ℓ)
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The condensed integral compactly supported push to the geometric point. -/
abbrev integralGeometricLowerShriek
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)] :=
  PadicIntegersRingObj.boundedConstructibleLowerShriek (k := AlgebraicClosure k) ℓ E.1
    (X := geometricFiberOver X) (Y := fourierBase (AlgebraicClosure k))
    (toFourierBase (geometricFiberOver X))

set_option maxHeartbeats 5000000 in
/-- The termwise rational scalar extension of an integral cochain model computes the
degreewise compactly supported cohomology dimensions of the Weil realization. -/
theorem finrank_geometricCompactRationalModel
    (T : Dᵇc((geometricFiberOver X).left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧)
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (P : CochainComplex (ModuleCat.{u + 1} (Shrink.{u + 1} (integers ℓ E.1))) ℤ)
    (eK : (schemeUpperStar ℓ X.hom.geometricFiberProj).obj K ≅
      (integralConstructibleToPadicAlgCl ℓ E (geometricFiberOver X).left).obj T) :
    letI : Fact (ringChar (AlgebraicClosure k)).Prime :=
      ⟨Algebra.ringChar_eq k (AlgebraicClosure k) ▸ Fact.out⟩
    letI : Fact (ringChar (AlgebraicClosure k) ≠ ℓ) :=
      ⟨Algebra.ringChar_eq k (AlgebraicClosure k) ▸ Fact.out⟩
    ∀ (eP : DerivedCategory.Q.obj P ≅ (pointFiberFunctorIntegral ℓ (AlgebraicClosure k) E).obj
      ((integralGeometricLowerShriek ℓ E X).obj T)) (i : ℤ),
      compactCohomologyDimension k ℓ X K i =
        Module.finrank (ULift.{u + 1} (PadicAlgCl ℓ))
          ((((ModuleCat.extendScalars.{u + 1, u + 1, u + 1}
            (integersToULift.{u} ℓ E.1)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj P).homology i) := by
  intro eP i
  let a := toFourierBase X
  have : IsSeparated a.left := inferInstanceAs (IsSeparated X.hom)
  have : LocallyOfFiniteType a.left := inferInstanceAs (LocallyOfFiniteType X.hom)
  have : QuasiCompact a.left := inferInstanceAs (QuasiCompact X.hom)
  let M := (schemeUpperStar ℓ (Scheme.specAlgebraicClosure k).hom).obj
    ((boundedConstructibleLowerShriek ℓ a).obj K)
  let N := (integralGeometricLowerShriek ℓ E X).obj T
  let a' := toFourierBase (geometricFiberOver X)
  let e₁ : M ≅
      (geometricFiberLowerShriek ℓ X).obj ((schemeUpperStar ℓ X.hom.geometricFiberProj).obj K) :=
    (compactSupportGeometricFiberIso ℓ X).app K
  let e₂ := (compactSupportIntegralRationalizationIso (k := AlgebraicClosure k)
    ℓ E (f := a') (compactificationOverField a')).app T
  let e₃ : M ≅ (integralConstructibleToPadicAlgCl ℓ E (point (AlgebraicClosure k)).left).obj N :=
    e₁ ≪≫ (geometricFiberLowerShriek ℓ X).mapIso eK ≪≫ e₂.symm
  let eD := (pointFiberFunctor ℓ (AlgebraicClosure k)).mapIso e₃ ≪≫
    integralPointFiberRationalModelIso ℓ E (AlgebraicClosure k) N P eP
  let eH := (DerivedCategory.homologyFunctor _ i).mapIso eD ≪≫
    (DerivedCategory.homologyFunctorFactors _ i).app _
  exact (compactCohomologyDimension_pointFiber_lowerShriek ℓ a K i).trans
    eH.toLinearEquiv.finrank_eq

end Langlands.Henniart.Laumon
