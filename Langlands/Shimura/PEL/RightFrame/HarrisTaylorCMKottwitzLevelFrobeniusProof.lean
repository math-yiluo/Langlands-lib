import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCoefficientPurity
import Langlands.Shimura.PEL.HarrisTaylorCMLambdaAdmissibleProof
import Langlands.Geometry.EtaleCohomologyDerivedCategoryIndependence
import Langlands.Geometry.EtaleModelCohomologyProjection
import Langlands.LinearAlgebra.IntertwiningEigenvalues

/-! # Specialization of the Harris Frobenius on level cohomology -/

noncomputable section

universe wS wR

open _root_.CategoryTheory _root_.CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
open scoped TensorProduct
open MeasureTheory

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Shimura.IsotypicGaloisAction
open Langlands.Shimura.ContinuousIsotypicGaloisRepresentation
open Langlands.GaloisRepresentation (chosenClosureEmbedding padicAlgClComplexEquiv
  coefficientCompletionEmbedding geometricFrobeniusLift)
open Langlands.Shimura.DecompositionGroupAction (geometricFrobenius localRestriction)
open Langlands.Shimura.LevelHecke (LevelHeckeAlgebra heckeModelExtendScalars)
open Langlands.Shimura.HeckeMultiplicityGaloisRepresentation (fixedVectorsHeckeMap)
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart LocalPoints SqrtPrime)
open Langlands.Shimura.KottwitzDual (IsKottwitzFramePolynomial)
open Langlands.Cohomology.Weights
open Langlands.AlgebraicGeometry
open Langlands.Shimura.LevelHecke (fixedVectorsActionFunctor_obj_ρ)

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (U : SmallCMLevel D)

open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Geometry.EtaleSmoothProperPurity
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open EtaleDerivedSections EtaleInverseImage EtaleDerivedGlobalPullback
open Langlands.LinearAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

private theorem frobenius_closed_diagram
    {F : Type} [Field F] [NumberField F] (v : Global.FinitePlace F)
    {X : Scheme.{0}} (f : X ⟶ Spec (.of
      (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F v)))
    {R : Type} [CommRing R] (T : ℕᵒᵖ ⥤ ModuleSheaf X R)
    [HasDerivedCategory.{wS} (ModuleSheaf (placeGeometricSpecialFibre v f) R)]
    [HasDerivedCategory.{wR} (ModuleCat.{0} R)] (i j : ℕ) :
    let c := pullback.fst f (Spec.map (CommRingCat.ofHom
      (IsLocalRing.residue (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F v))))
    let p := placeGeometricSpecialToClosedFibre v f
    let q := placeGeometricSpecialProjection v f
    let L := T ⋙ inverseImage c R
    let S := L ⋙ inverseImage p R
    let Fj := placeGeometricSpecialFrobenius v f j
    let φ : S ⋙ inverseImage Fj R ⟶ S :=
      (Functor.associator L (inverseImage p R) (inverseImage Fj R)).hom ≫
        Functor.whiskerLeft L (frobeniusCoefficient (placeClosedFibreStructure v f) p Fj j
          (placeGeometricSpecialFrobenius_closed v f j))
    let e := Functor.associator T (inverseImage c R) (inverseImage p R) ≪≫
      Functor.isoWhiskerLeft T (projectionInverseImageIso R c q p
        (placeGeometricSpecialToClosedFibre_fst v f))
    let eH := Functor.isoWhiskerRight e (cohomology (placeGeometricSpecialFibre v f) R i)
    frobeniusOperator i φ ≫ eH.hom =
      eH.hom ≫ placeGeometricSpecialFrobeniusNatTrans v f T i j := by
  dsimp only
  apply NatTrans.ext
  funext k
  simp only [NatTrans.comp_app, frobeniusOperator, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Iso.trans_hom, Functor.associator_hom_app, Category.id_comp]
  let c := pullback.fst f (Spec.map (CommRingCat.ofHom
    (IsLocalRing.residue (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F v))))
  let G := (inverseImage c R).obj (T.obj k)
  let e := (cohomology (placeGeometricSpecialFibre v f) R i).map
    ((projectionInverseImageIso R c (placeGeometricSpecialProjection v f)
      (placeGeometricSpecialToClosedFibre v f) (placeGeometricSpecialToClosedFibre_fst v f)).hom.app
      (T.obj k))
  change cohomologyPullbackWithCoefficients (placeGeometricSpecialFrobenius v f j) R i
    ((frobeniusCoefficient (placeClosedFibreStructure v f)
      (placeGeometricSpecialToClosedFibre v f) (placeGeometricSpecialFrobenius v f j) j
      (placeGeometricSpecialFrobenius_closed v f j)).app G) ≫ e =
    e ≫ placeGeometricSpecialFrobeniusOperator v f (T.obj k) i j
  rw [cohomologyPullbackWithCoefficients_placeLefschetzFrobenius,
    placeGeometricSpecialFrobeniusOperator, ← modelCohomologyPullback_geometricFrobenius]
  exact modelCohomologyPullback_paste _ _ _ (placeGeometricSpecialToClosedFibre_fst v f)
    _ (placeGeometricSpecialMap_closed v f (geometricFrobeniusLift v ^ j))
    (placeGeometricSpecialMap_over v f (geometricFrobeniusLift v ^ j)) (T.obj k) i

private theorem hasEigenvalue_baseChanges_of_comm
    {R S B : Type} [CommRing R] [CommRing S] [CommRing B] [Algebra R S] [Algebra S B]
    {P Q : ModuleCat R} (e : P ≅ Q) (f : P ⟶ P) (g : Q ⟶ Q)
    (h : f ≫ e.hom = e.hom ≫ g) (z : B) :
    Module.End.HasEigenvalue ((f.hom.baseChange S).baseChange B) z ↔
      Module.End.HasEigenvalue ((g.hom.baseChange S).baseChange B) z := by
  have hS := congrArg (fun (t : P ⟶ Q) => t.hom.baseChange S) h
  simp only [ModuleCat.hom_comp, LinearMap.baseChange_comp] at hS
  refine hasEigenvalue_baseChange_iff B (e.toLinearEquiv.baseChange R S P Q)
    (f := f.hom.baseChange S) (g := g.hom.baseChange S) ?_ z
  intro x
  change e.hom.hom.baseChange S (f.hom.baseChange S x) =
    g.hom.baseChange S (e.hom.hom.baseChange S x)
  exact DFunLike.congr_fun hS x

/-- Geometric Frobenius on the fixed vectors has the eigenvalues of the
coefficient Frobenius on the closed fibre. -/
theorem cmHarrisLevelFrobeniusSpecialization :
    CMHarrisLevelFrobeniusSpecializationStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U := by
  intro hdiv v ℓ _ dR M lam dS
  dsimp only
  intro ι i z
  let R := HarrisCoefficientIntegers K ℓ
  let Λ := FiniteCompletion K lam.1
  let : Algebra R Λ := harrisCoefficientComponentAlgebra K ℓ lam
  let : Algebra Λ ℂ := ι.toAlgebra
  let γ := localRestriction v (chosenClosureEmbedding (FinitePlace.embedding (K := F) v))
    (geometricFrobeniusLift v)
  let H := cmHarrisLambdaCohomology D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ ℓ existence geometry (hRigid U) lam i
  have hfix := (cmHarrisLambdaTowerAdmissibleContinuous D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
    hRigid lam i hdiv).1
  let ef := cmHarrisLambdaTowerExtendScalarsFixedVectorsIso D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ℓ ρ existence geometry
    hRigid lam i Λ hfix U
  let A := (H.ρ γ).asHom.hom
  let lid : Λ ⊗[Λ] H.V ≃ₗ[Λ] H.V := TensorProduct.lid Λ H.V
  have hlid : ∀ x, lid (A.baseChange Λ x) = A (lid x) := by
    have he : lid.toLinearMap.comp (A.baseChange Λ) = A.comp lid.toLinearMap := by
      apply TensorProduct.AlgebraTensorModule.ext
      intro a x
      change lid (A.baseChange Λ (a ⊗ₜ[Λ] x)) = A (lid (a ⊗ₜ[Λ] x))
      rw [LinearMap.baseChange_tmul]
      exact (map_smul A a x).symm
    exact DFunLike.congr_fun he
  let eF := (Action.forget (ModuleCat Λ) (Field.absoluteGaloisGroup F)).mapIso ef.symm
  refine (hasEigenvalue_baseChange_iff ℂ eF.toLinearEquiv ?_ z).trans
    ((hasEigenvalue_baseChange_iff ℂ lid hlid z).trans ?_)
  · intro x
    rw [Iso.toLinearEquiv_apply, Iso.toLinearEquiv_apply]
    have hγ := congrArg (fun t => t.hom x) (ef.inv.comm γ)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, fixedVectorsActionFunctor_obj_ρ,
      ModuleCat.hom_ofHom, LatticeGaloisRepresentation.baseChangeAction_ρ_hom] at hγ
    exact hγ
  let eS := cmHarrisLambdaSpecializationIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U v ρ ℓ existence geometry (hRigid U) M i lam
  have hs := cmHarrisLambdaSpecializationIso_geometricFrobenius D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q U v ρ ℓ existence geometry
    (hRigid U) M i lam 1
  rw [pow_one] at hs
  let dStd := HasDerivedCategory.standard
    (ModuleSheaf (placeGeometricSpecialFibre v M.model.hom) (HarrisCoefficientIntegers K ℓ))
  let T := @placeGeometricSpecialFrobeniusNatTrans
    F _ _ v _ M.model.hom R _ dS dR _ _ M.coefficients i 1
  have hF : @placeGeometricSpecialFrobeniusNatTrans
      F _ _ v _ M.model.hom R _ dStd dR _ _ M.coefficients i 1 = T := by
    apply NatTrans.ext
    funext r
    simp only [T, placeGeometricSpecialFrobeniusNatTrans, placeGeometricSpecialFrobeniusOperator,
      cohomologyPullbackWithCoefficients]
    rw [cohomologyPullback_eq_of_hasDerivedCategory
      (dY := dStd) (dZ := dStd) (dR := dR) (dY' := dS) (dZ' := dS) (dR' := dR)]
  rw [hF] at hs
  refine (hasEigenvalue_baseChange_iff ℂ eS.toLinearEquiv
    (f := A) (g := (limMap T).hom.baseChange Λ) ?_ z).trans ?_
  · intro x
    change eS.hom.hom (A x) = (limMap T).hom.baseChange Λ (eS.hom.hom x)
    exact DFunLike.congr_fun hs x
  have he := @frobenius_closed_diagram F _ _ v _ M.model.hom R _ M.coefficients dS dR i 1
  dsimp only at he
  let e := Functor.isoWhiskerRight
    (Functor.associator M.coefficients _ _ ≪≫ Functor.isoWhiskerLeft M.coefficients
      (projectionInverseImageIso R _ _ _ (placeGeometricSpecialToClosedFibre_fst v M.model.hom)))
    (cohomology (placeGeometricSpecialFibre v M.model.hom) R i)
  refine (hasEigenvalue_baseChanges_of_comm (S := Λ) (lim.mapIso e)
    _ (limMap T) ?_ z).symm
  change lim.map _ ≫ lim.map e.hom = lim.map e.hom ≫ lim.map T
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun f => lim.map f) he

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
