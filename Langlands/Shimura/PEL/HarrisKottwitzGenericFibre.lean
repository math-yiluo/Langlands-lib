import Langlands.Shimura.PEL.HarrisKottwitzPrimeToLevelPresheaf
import Langlands.Shimura.PEL.HarrisTaylorCMPolarizedDisconnectedPresheaf
import Langlands.Shimura.PEL.HarrisTaylorCMHarrisLevels
import Langlands.Shimura.Unitary.HarrisCMTypePlaces
import Langlands.Shimura.Unitary.KottwitzChart
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! # The generic-fibre comparison at the lattice stabilizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    (p : ℕ) [Fact p.Prime]

private def completionEquiv (v : Global.FinitePlace ℚ)
    (hv : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = p) :
    FiniteCompletion ℚ v ≃A[ℚ] ℚ_[p] := by
  subst p
  exact Rat.HeightOneSpectrum.adicCompletion.padicEquiv v

/-- The actual completion at the place of `ℚ` above `p` has coefficient field `ℚ_p`. -/
def rationalPlaceCompletionEquiv : FiniteCompletion ℚ (rationalPrimePlace p) ≃A[ℚ] ℚ_[p] :=
  completionEquiv p (rationalPrimePlace p)
    (congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _))

/-- View the underlying unit of a local Harris point in the tensor algebra of the lattice. -/
abbrev localPointAtPadic
    (g : D.rationalInvolution.Points (FiniteCompletion ℚ (rationalPrimePlace p))) :
    ℚ_[p] ⊗[ℚ] A :=
  ((D.rationalInvolution.pointsMap (rationalPlaceCompletionEquiv p).toAlgEquiv.toAlgHom g).val.1 :
    ℚ_[p] ⊗[ℚ] A)

/-- A supplied hyperspecial compact open whose subgroup is exactly the stabilizer of the
self-dual lattice preserved by the order of the prime-local PEL datum. -/
structure PrimeLocalHyperspecialLevel (Dat : HarrisKottwitzPrimeLocalDatum D C p) where
  level : CompactOpenLevel (D.rationalInvolution.Points (FiniteCompletion ℚ (rationalPrimePlace p)))
  hyperspecial : KottwitzUnramified.IsHyperspecialLevel D (rationalPrimePlace p) level.subgroup
  stabilizer : ∀ g, g ∈ level.subgroup ↔
    (fun x => x * localPointAtPadic D p g) '' (Dat.lattice : Set (ℚ_[p] ⊗[ℚ] A)) = Dat.lattice

variable {D C p}

/-- The fixed factor in the rational Harris split level category, transported from the
specified lattice stabilizer at the unique place above `p`. -/
def PrimeLocalHyperspecialLevel.dividingLevel {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) :
    CompactOpenLevel (D.rationalInvolution.DividingPoints p)ᵐᵒᵖ :=
  cmPrimeDividingLevel D p Fact.out ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩ Kp.level

/-- Send each away level to the product with the fixed hyperspecial level. The arrow with
operator `g` has full operator given by `(1, g)` in the published splitting. -/
def PrimeLocalHyperspecialLevel.productLevelFunctor {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) : TameLevel D p ⥤ HarrisLevel D :=
  (CompactOpenLevel.awayOver (cmPrimeToSplit D p (Fact.out : p.Prime).ne_zero)
    Kp.dividingLevel).functor

@[simp] theorem PrimeLocalHyperspecialLevel.productLevelFunctor_obj_op
    {Dat : HarrisKottwitzPrimeLocalDatum D C p} (Kp : PrimeLocalHyperspecialLevel D C p Dat)
    (U : CompactOpenLevel (D.rationalInvolution.PrimeToPoints p)) :
    Kp.productLevelFunctor.obj U.op =
      (cmPrimeAdelicLevel D p Fact.out ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩
        Kp.level U).op :=
  transport_cmPrimeToSplit_symm_prod_cmPrimeDividingLevel D p Fact.out
    ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩ Kp.level U

@[simp] theorem PrimeLocalHyperspecialLevel.productLevelFunctor_map_element
    {Dat : HarrisKottwitzPrimeLocalDatum D C p} (Kp : PrimeLocalHyperspecialLevel D C p Dat)
    {U W : TameLevel D p} (f : U ⟶ W) :
    (Kp.productLevelFunctor.map f).element =
      (cmPrimeToSplit D p (Fact.out : p.Prime).ne_zero).symm (1, f.element) := rfl

/-- The generic base change of the prime-local ring of integers to the Harris CM field. -/
def primeLocalGenericMap (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)) :=
  Spec.map (CommRingCat.ofHom (primeLocalRingOfIntegersToField K p))

variable (E K) in
/-- The automorphism of the CM base induced by complex conjugation. -/
def cmConjugationBaseMap : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (cmConjugation E K).toRingHom)

/-- Evaluating the normalized Harris reflex structure at the conjugated CM map
recovers the reflex structure used by the prime-local datum. -/
theorem harrisTaylorReflexStructure_cmConjugation
    {S : Scheme.{0}} (s : S ⟶ Spec (CommRingCat.of K)) :
    D.harrisTaylorReflexStructure C (s ≫ cmConjugationBaseMap E K) =
      D.harrisReflexStructure C s := by
  have hcomp :
      CommRingCat.ofHom (D.harrisTaylorReflexToCM C).toRingHom ≫
        CommRingCat.ofHom (cmConjugation E K).toRingHom =
      CommRingCat.ofHom (D.harrisReflexToCM C).toRingHom := by
    ext t
    exact cmConjugation_involutive E K (D.harrisReflexToCM C t)
  rw [harrisTaylorReflexStructure, harrisReflexStructure, Category.assoc,
    cmConjugationBaseMap, harrisTaylorCMToReflexBase, harrisCMToReflexBase,
    ← Spec.map_comp, hcomp]

/-- After restriction to the generic base the reference determinant has the prescribed
reflex-field transport, on the full order basis. -/
theorem genericSectionDeterminant (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    {S : Scheme.{0}} (s : S ⟶ Spec (CommRingCat.of K)) (W : S.Opens) :
    Dat.sectionDeterminant (s ≫ primeLocalGenericMap K p) W =
      MvPolynomial.map (secHom s W).hom
        (D.kottwitzReflexDeterminantBaseChange C
          (isCMSection_harrisCMSection E (algebraMap L K) τ₀)
          (fun i => (Dat.basis i : A)) (D.harrisReflexToCM C).toRingHom) := by
  rw [HarrisKottwitzPrimeLocalDatum.sectionDeterminant, ← Dat.determinant_map,
    MvPolynomial.map_map, primeLocalGenericMap, secHom_postcomp_specMap, CommRingCat.hom_comp]
  rfl

/-- On every open, the generic integral determinant on the order basis is the reference
determinant for the normalized rational Harris problem with the conjugated CM map. -/
theorem genericSectionDeterminant_eq_rational (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    {S : Scheme.{0}} (s : S ⟶ Spec (CommRingCat.of K)) (W : S.Opens) :
    Dat.sectionDeterminant (s ≫ primeLocalGenericMap K p) W =
      D.kottwitzReflexDeterminantBaseChange C
        (isCMSection_harrisCMSection E (algebraMap L K) τ₀)
        (fun i => (Dat.basis i : A))
        (secHom (D.harrisTaylorReflexStructure C (s ≫ cmConjugationBaseMap E K)) W).hom := by
  rw [harrisTaylorReflexStructure_cmConjugation, D.secHom_harrisReflexStructure C s W]
  simpa only [kottwitzReflexDeterminantBaseChange, MvPolynomial.map_map,
    CommRingCat.hom_comp, CommRingCat.hom_ofHom] using genericSectionDeterminant Dat s W

variable (D C)
    (P : Prerequisites.{0})
    (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)

/-- Use every test scheme on which the full disconnected rational Harris presheaf is defined. -/
abbrev GenericBases := ComponentwiseAdmissibleCMBaseCategory D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality

/-- Regard a generic test scheme as prime-local via the map of actual coefficient rings. -/
def genericBaseFunctor (p : ℕ) [Fact p.Prime] : GenericBases D C P ⥤ PrimeLocalBases K p where
  obj X := ⟨(Over.map (primeLocalGenericMap K p)).obj X.obj, X.property.locallyNoetherian⟩
  map f := ObjectProperty.homMk ((Over.map (primeLocalGenericMap K p)).map f.hom)

/-- Postcompose with the CM involution. Admissibility uses the underlying open connected
component schemes. The functor uses the same underlying scheme morphism on each arrow. -/
def cmConjugationBaseFunctor : GenericBases D C P ⥤ GenericBases D C P where
  obj X := ⟨(Over.map (cmConjugationBaseMap E K)).obj X.obj,
    { locallyNoetherian := X.property.locallyNoetherian
      components := fun c => { __ := X.property.components c } }⟩
  map f := ObjectProperty.homMk ((Over.map (cmConjugationBaseMap E K)).map f.hom)

/-- The full rational Harris moduli presheaf at the product levels, transported along CM
conjugation to use the reflex structure of the prime-local datum. -/
def rationalProductPresheaf {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) :
    (GenericBases D C P)ᵒᵖ ⥤ (TameLevel D p ⥤ Type 1) :=
  (cmConjugationBaseFunctor D C P).op ⋙
    disconnectedClassTowerPresheaf D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality
      dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale ⋙
    (Functor.whiskeringLeft (TameLevel D p) (HarrisLevel D) (Type 1)).obj Kp.productLevelFunctor

/-- At the supplied hyperspecial lattice stabilizer, the generic restriction of the
componentwise integral quadruple presheaf is naturally isomorphic to the full
componentwise rational Harris presheaf at the product levels after CM conjugation of the
rational base convention. Naturality includes every tame restriction and translation and
every map of generic bases. -/
def GenericFibreComparisonStatement (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) : Prop :=
  Nonempty ((genericBaseFunctor D C P p).op ⋙
      WithAwayLevel.classTowerPresheaf Dat P hAway compatibility ≅
    rationalProductPresheaf D C P dualityNaturality (h := h) compatibility Kp)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
