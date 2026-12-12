import Langlands.Shimura.PEL.HarrisKottwitzUnramifiedFixedPointSections
import Langlands.Geometry.EtaleFrobeniusOperatorTransport
import Langlands.LinearAlgebra.IntertwiningEigenvalues
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientModel
import Langlands.Shimura.PEL.HarrisKottwitzFixedPointSections

/-! # Reduction of coefficient purity to the generic point action -/

noncomputable section

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open _root_.AlgebraicGeometry _root_.CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.Cohomology.Weights
open Langlands.GaloisRepresentation Langlands.Geometry
open EtaleDerivedSections EtaleFrobeniusCorrespondenceLefschetz EtaleInverseImage
open EtaleFrobeniusOperatorTransport EtaleSmoothProperPurity
open Langlands.LinearAlgebra Langlands.Shimura.PEL.HarrisKottwitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {F : Type} [Field F] [NumberField F] (v : Global.FinitePlace F)
variable {R : Type} [CommRing R]

local notation "O" => v.valuationSubringAtPrime F
local notation "Fv" => Global.FiniteCompletion F v
local notation "Ω" => AlgebraicClosure Fv
local notation "Spec[" T "]" => Spec (CommRingCat.of T)
local notation "sp[" φ "]" => Spec.map (CommRingCat.ofHom φ)
local notation "t₀" => sp[residue O]
local notation "tF" => sp[RingHom.comp (algebraMap Fv Ω) (FinitePlace.embedding v)]

/-- The point action on generic coefficient sections after taking the inverse
limit and extending scalars to the coefficient field. -/
def genericPointFrobeniusOperator {Y : Scheme} (D : ℕᵒᵖ ⥤ ModuleSheaf Y R)
    (x : Spec[Ω] ⟶ Y) (g : LocalGroup v) (hx : sp[g.toRingHom] ≫ x = x)
    (K : Type) [Field K] [Algebra R K] :
    Module.End K (lambdaSpace K ((D ⋙ inverseImage x R) ⋙ sections Spec[Ω] R)) :=
  (limMap (pointSectionsPullback D x sp[g.toRingHom] hx)).hom.baseChange K

set_option maxHeartbeats 2500000 in
/-- The closed system of a smooth proper coefficient model is pointwise pure
if the corresponding local geometric Frobenius powers have the required
Weil eigenvalues at generic points with unramified coefficient sections. -/
theorem coefficientModel_isPointwisePure_of_unramifiedGenericPointFrobenius
    {Y : Over Spec[F]} {D : ℕᵒᵖ ⥤ ModuleSheaf Y.left R}
    (M : CMHarrisCoefficientModel v Y D) (K : Type) [Field K] [Algebra R K] (w : ℤ)
    (hGeneric : ∀ (j : ℕ), 0 < j → ∀ (x : Spec[Ω] ⟶ Y.left),
      x ≫ Y.hom = tF →
      HasUnramifiedPointSections v D x →
      ∀ (hx : sp[RingEquiv.toRingHom (AlgEquiv.toRingEquiv (geometricFrobeniusLift v ^ j))] ≫ x = x)
        (ι : K →+* ℂ),
        letI := ι.toAlgebra
        ∀ z : ℂ, Module.End.HasEigenvalue
          ((genericPointFrobeniusOperator v D x (geometricFrobeniusLift v ^ j) hx K).baseChange ℂ) z →
          IsWeilNumber (residueCardinality v ^ j) w z) :
    IsPointwisePure (placeClosedFibreStructure v M.model.hom)
      (placeGeometricSpecialToClosedFibre v M.model.hom)
      (placeGeometricSpecialToResidueClosure v M.model.hom)
      (M.coefficients ⋙ inverseImage (pullback.fst M.model.hom t₀) R) K w := by
  intro j hj Fj hFj hFs T φ y ι
  let : Algebra K ℂ := ι.toAlgebra
  intro z hz
  let f := M.model.hom
  let : Smooth f := M.smooth
  let : IsClosedImmersion t₀ :=
    IsClosedImmersion.spec_of_surjective _ (residue_surjective (R := O))
  let c : placeClosedFibre v f ⟶ M.model.left := pullback.fst f t₀
  let : Mono c := inferInstanceAs (Mono (pullback.fst f t₀))
  let f₀ := placeClosedFibreStructure v f
  let pr := placeGeometricSpecialToClosedFibre v f
  let s := placeGeometricSpecialToResidueClosure v f
  have hc : c ≫ f = f₀ ≫ t₀ := pullback.condition
  have hpr : pr ≫ f₀ = s ≫ sp[localGeometricResidueMap v] :=
    placeGeometricSpecialToClosedFibre_snd v f
  let a := fixedPointGenericSectionsWithInertia v f f₀ c hc pr s hpr M.genericInclusion Y.hom
    M.genericPullback M.coefficients M.finiteLocallyConstant D M.genericComparison
    hj.ne' hFj y
  let T₀ := localOperator (S := T) φ (𝟙 _) y.1 y.2.2
  let Tη := pointSectionsPullback D a.1.1 _ a.1.2.2
  obtain ⟨e, he⟩ := exists_linearEquiv_conj_of_intertwines K a.2.1 T₀ Tη a.2.2.1
  have hzη := (hasEigenvalue_baseChange_iff ℂ e (f := (limMap T₀).hom.baseChange K)
    (g := (limMap Tη).hom.baseChange K) (fun x => DFunLike.congr_fun he x) z).mp hz
  rw [placeResidueField_card]
  exact hGeneric j hj a.1.1 a.1.2.1 a.2.2.2 a.1.2.2 ι z hzη

/-- Purity follows from the required Weil eigenvalues of the generic point
Frobenius operators over the finite-place completion. -/
theorem coefficientModel_isPointwisePure_of_genericPointFrobenius
    {Y : Over Spec[F]} {D : ℕᵒᵖ ⥤ ModuleSheaf Y.left R}
    (M : CMHarrisCoefficientModel v Y D) (K : Type) [Field K] [Algebra R K] (w : ℤ)
    (hGeneric : ∀ (j : ℕ), 0 < j → ∀ (x : Spec[Ω] ⟶ Y.left),
      x ≫ Y.hom = tF →
      ∀ (hx : sp[RingEquiv.toRingHom (AlgEquiv.toRingEquiv (geometricFrobeniusLift v ^ j))] ≫ x = x)
        (ι : K →+* ℂ),
        letI := ι.toAlgebra
        ∀ z : ℂ, Module.End.HasEigenvalue
          ((genericPointFrobeniusOperator v D x (geometricFrobeniusLift v ^ j) hx K).baseChange ℂ) z →
          IsWeilNumber (residueCardinality v ^ j) w z) :
    IsPointwisePure (placeClosedFibreStructure v M.model.hom)
      (placeGeometricSpecialToClosedFibre v M.model.hom)
      (placeGeometricSpecialToResidueClosure v M.model.hom)
      (M.coefficients ⋙ inverseImage (pullback.fst M.model.hom t₀) R) K w :=
  coefficientModel_isPointwisePure_of_unramifiedGenericPointFrobenius v M K w
    (fun j hj x hbase _ => hGeneric j hj x hbase)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
