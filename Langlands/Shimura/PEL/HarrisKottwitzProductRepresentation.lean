import Langlands.Shimura.PEL.HarrisKottwitzConjugateGeneric
import Langlands.Shimura.PEL.HarrisTaylorCMSchemeLevels

/-! # The represented generic Harris tower at the product levels -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard
open Langlands.Shimura.PEL.HarrisPolarizedWeilLevel Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
variable {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
variable [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
variable (C : HarrisSignatureCharts D.toSecondKindInvolution n
  (harrisCMSection E (algebraMap L F) τ₀)) (P : Prerequisites.{0})
variable (p : ℕ) [Fact p.Prime]

/-- The full subcategory of away levels satisfying the rational smallness condition
at a place not dividing `p`. -/
abbrev SmallTameLevel := ObjectProperty.FullSubcategory (D.rationalInvolution.PrimeToLevelSufficientlySmall p)

variable {D C p}
variable {Dat : HarrisKottwitzPrimeLocalDatum D C p} (Kp : PrimeLocalHyperspecialLevel D C p Dat)

/-- The hyperspecial product of a small tame level is a small rational Harris level.
This lift of the product-level functor preserves the translating element of each arrow. -/
def PrimeLocalHyperspecialLevel.smallProductLevelFunctor : SmallTameLevel D p ⥤ SmallCMLevel D where
  obj U :=
    letI := D.finite
    letI : Module.Finite ℚ A := Module.Finite.trans F A
    ⟨Kp.productLevelFunctor.obj U.obj,
      D.rationalInvolution.levelSufficientlySmall_transport_prod_of_primeTo
        (Fact.out : p.Prime).ne_zero Kp.dividingLevel U.property⟩
  map f := ObjectProperty.homMk (Kp.productLevelFunctor.map f.hom)
  map_id X := ObjectProperty.hom_ext _ (Kp.productLevelFunctor.map_id X.obj)
  map_comp f g := ObjectProperty.hom_ext _ (Kp.productLevelFunctor.map_comp f.hom g.hom)

variable (D C p)
variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
variable (compatibility : RelativeFiniteWeilTransitionStatement.{0})
variable {h : Global.RationalProfiniteIntegerAdeleComparison}
variable (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)

local notation "Bases" => GenericBases D C P
local notation "conj" => cmConjugationBaseFunctor D C P
local notation "T" => conj ⋙ genericBaseFunctor D C P p
set_option hygiene false in
local notation "I" => WithAwayLevel.classTowerPresheaf Dat P hAway compatibility
local notation "Q" => disconnectedClassTowerPresheaf D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale
set_option hygiene false in
local notation "inc" => ObjectProperty.ι (D.rationalInvolution.PrimeToLevelSufficientlySmall p)

/-- After taking the prime-local generic fibre with its conjugate CM structure,
the moduli comparison has the usual rational base and the hyperspecial product levels. -/
def cmPrimeLocalConjugatePresheafComparison
    (hGen : GenericFibreComparisonStatement D C P dualityNaturality compatibility hAway Dat Kp) :
    (T).op ⋙ I ≅ Q ⋙ (Functor.whiskeringLeft _ _ _).obj Kp.productLevelFunctor := by
  let W : (HarrisLevel D ⥤ Type 1) ⥤ (TameLevel D p ⥤ Type 1) :=
    (Functor.whiskeringLeft _ _ _).obj Kp.productLevelFunctor
  let e : ((genericBaseFunctor D C P p).op ⋙ I) ≅ (conj).op ⋙ (Q ⋙ W) :=
    Classical.choice hGen
  let sq : (conj).op ⋙ (conj).op ≅ 𝟭 Basesᵒᵖ :=
    (NatIso.op (cmConjugationBaseFunctorSquared D C P)).symm
  let a := Functor.isoWhiskerLeft (conj).op e
  exact a ≪≫ (Functor.associator (conj).op (conj).op (Q ⋙ W)).symm ≪≫
    Functor.isoWhiskerRight sq (Q ⋙ W) ≪≫ Functor.leftUnitor (Q ⋙ W)

variable (existence : RelativeDualSchemeExistenceStatement.{0})
variable (geometry : RelativeDualSchemeGeometryStatement.{0})
variable (R : SmallTameLevel D p ⥤ PrimeLocalBases F p)
variable (hR : ∀ U, Smooth ((R.obj U).obj.hom))

/-- The conjugated generic fibres of an integral tower form a tower on admissible CM bases. -/
def cmPrimeLocalConjugateGenericTower : SmallTameLevel D p ⥤ Bases where
  obj U := cmPrimeLocalConjugateGenericBase D C P p existence geometry (R.obj U) (hR U)
  map {U V} f := cmPrimeLocalConjugateGenericMap D C P p existence geometry (hR U) (hR V) (R.map f)
  map_id U := by
    apply ObjectProperty.hom_ext
    simp [cmPrimeLocalConjugateGenericMap, cmPrimeLocalConjugateGenericBase]
  map_comp f g := by
    apply ObjectProperty.hom_ext
    simp [cmPrimeLocalConjugateGenericMap]

local notation "genTower" => cmPrimeLocalConjugateGenericTower D C P p existence geometry R hR

/-- On taking the conjugated generic fibres, integral representation naturally
restricts to representation of the corresponding presheaf on rational bases. -/
def cmPrimeLocalConjugateGenericTowerRepresentation
    (r : R ⋙ uliftYoneda.{1} ≅ inc ⋙ (I).flip) :
    genTower ⋙ uliftYoneda.{1} ≅ inc ⋙ ((T).op ⋙ I).flip :=
  NatIso.ofComponents
    (fun U => cmPrimeLocalConjugateGenericPoints D C P p existence geometry (R.obj U) (hR U) ≪≫
      Functor.isoWhiskerLeft (T).op (r.app U))
    (by
      intro U V f
      change uliftYoneda.{1}.map
          (cmPrimeLocalConjugateGenericMap D C P p existence geometry (hR U) (hR V) (R.map f)) ≫
          ((cmPrimeLocalConjugateGenericPoints D C P p existence geometry (R.obj V) (hR V)).hom ≫
            Functor.whiskerLeft (T).op (r.hom.app V)) =
        ((cmPrimeLocalConjugateGenericPoints D C P p existence geometry (R.obj U) (hR U)).hom ≫
          Functor.whiskerLeft (T).op (r.hom.app U)) ≫
            Functor.whiskerLeft (T).op ((inc ⋙ (I).flip).map f)
      rw [← Category.assoc, cmPrimeLocalConjugateGenericPoints_naturality, Category.assoc,
        Category.assoc]
      apply congrArg ((cmPrimeLocalConjugateGenericPoints D C P p existence geometry
        (R.obj U) (hR U)).hom ≫ ·)
      exact congrArg (Functor.whiskerLeft (T).op) (r.hom.naturality f))

local notation "moduli" => smallLevelClassPresheafTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale

/-- The rational moduli comparison as an isomorphism of presheaves indexed by
small tame levels. -/
def cmPrimeLocalProductPresheafComparison
    (hGen : GenericFibreComparisonStatement D C P dualityNaturality compatibility hAway Dat Kp) :
    inc ⋙ ((T).op ⋙ I).flip ≅ Kp.smallProductLevelFunctor ⋙ moduli :=
  Functor.isoWhiskerLeft inc
    ((flipFunctor _ _ _).mapIso (cmPrimeLocalConjugatePresheafComparison D C P p Kp
      dualityNaturality compatibility hAway hGen))

variable (r : R ⋙ uliftYoneda.{1} ≅ inc ⋙ (I).flip)
variable (hGen : GenericFibreComparisonStatement D C P dualityNaturality compatibility hAway Dat Kp)
variable (q : CMRepresentabilityStatement D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale)

local notation "chosen" => chosenCMLevelRepresentation D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale q
local notation "baseTower" => representedCMBaseTower D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality P.polarizationBaseChange compatibility h torsionFiniteEtale chosen

/-- The conjugated generic tower of the integral representations identifies with
the rational Harris tower at the product levels, including all transporter arrows. -/
def cmPrimeLocalConjugateTowerComparison :
    genTower ≅ Kp.smallProductLevelFunctor ⋙ baseTower :=
  let a := cmPrimeLocalConjugateGenericTowerRepresentation D C P p compatibility hAway
    existence geometry R hR r ≪≫
    cmPrimeLocalProductPresheafComparison D C P p Kp dualityNaturality compatibility hAway hGen
  let d := Functor.isoWhiskerLeft Kp.smallProductLevelFunctor
    (representedCMBaseTowerRepresentation D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality dualityNaturality
      P.polarizationBaseChange compatibility h torsionFiniteEtale chosen)
  let e := a ≪≫ d.symm
  NatIso.ofComponents
    (fun U => (ULiftYoneda.fullyFaithful.{1} Bases).preimageIso (e.app U))
    (by
      intro U V f
      apply (ULiftYoneda.fullyFaithful.{1} Bases).map_injective
      simpa using e.hom.naturality f)

/-- The generic tower isomorphism induces the moduli comparison on points. -/
theorem cmPrimeLocalConjugateTowerComparison_represents (U : SmallTameLevel D p) :
    uliftYoneda.{1}.map ((cmPrimeLocalConjugateTowerComparison D C P p Kp dualityNaturality
      compatibility hAway existence geometry R hR r hGen q).hom.app U) ≫
        (chosen (Kp.smallProductLevelFunctor.obj U)).represents.hom =
      (cmPrimeLocalConjugateGenericTowerRepresentation D C P p compatibility hAway
          existence geometry R hR r ≪≫ cmPrimeLocalProductPresheafComparison D C P p Kp
          dualityNaturality compatibility hAway hGen).hom.app U := by
  simp [cmPrimeLocalConjugateTowerComparison, representedCMBaseTowerRepresentation, Category.assoc]

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
