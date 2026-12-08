import Langlands.Shimura.PEL.HarrisKottwitzConjugateTrait
import Langlands.Shimura.PEL.HarrisTaylorCMBaseAdmissibility

/-! # The points of the conjugated generic fibre -/

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Global Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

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

local notation "Bases" => GenericBases D C P

/-- The CM involution applied twice to the CM base is the identity. -/
theorem cmConjugationBaseMap_squared (E F : Type) [Field E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyComplex F]
    [Algebra E F] [Algebra.IsQuadraticExtension E F] :
    cmConjugationBaseMap E F ≫ cmConjugationBaseMap E F = 𝟙 _ := by
  rw [cmConjugationBaseMap, ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  ext x
  exact cmConjugation_involutive E F x

/-- Postcomposition by CM conjugation is involutive on the category of admissible bases. -/
def cmConjugationBaseFunctorSquared :
    cmConjugationBaseFunctor D C P ⋙ cmConjugationBaseFunctor D C P ≅ 𝟭 Bases :=
  NatIso.ofComponents
    (fun X => (ObjectProperty.fullyFaithfulι _).preimageIso
      (Over.isoMk (Iso.refl _) (by
        change X.obj.hom = (X.obj.hom ≫ cmConjugationBaseMap E F) ≫ cmConjugationBaseMap E F
        rw [Category.assoc, cmConjugationBaseMap_squared, Category.comp_id])))
    (by
      intro X Y f
      apply (ObjectProperty.fullyFaithfulι _).faithful.map_injective
      apply Over.OverMorphism.ext
      simp [cmConjugationBaseFunctor])

variable (p : ℕ) [Fact p.Prime]
variable (existence : RelativeDualSchemeExistenceStatement.{0})
variable (geometry : RelativeDualSchemeGeometryStatement.{0})

local notation "b" => primeLocalGenericMap F p
local notation "c" => cmConjugationBaseMap E F
local notation "G" => Over.pullback b ⋙ Over.pullback c
local notation "B" => PrimeLocalBases F p
local notation "T" => cmConjugationBaseFunctor D C P ⋙ genericBaseFunctor D C P p

/-- The normalized rational base of the generic fibre of a smooth prime-local scheme. -/
def cmPrimeLocalConjugateGenericBase (X : B) (hX : Smooth X.obj.hom) : Bases :=
  ⟨(G).obj X.obj,
    haveI : Smooth ((G).obj X.obj).hom :=
      MorphismProperty.pullback_snd (P := @Smooth) _ _
        (MorphismProperty.pullback_snd (P := @Smooth) _ _ hX)
    smoothComponentwiseAdmissibleCMBase_of_relativeDual D C P.preservation P.composition
      P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square
      P.universality existence geometry _⟩

/-- Points of the conjugated generic fibre agree with integral points on the same
test schemes after conjugating their CM structure map and viewing them as prime-local. -/
def cmPrimeLocalConjugateGenericPoints (X : B) (hX : Smooth X.obj.hom) :
    uliftYoneda.{1}.obj (cmPrimeLocalConjugateGenericBase D C P p existence geometry X hX) ≅
      (T).op ⋙ uliftYoneda.{1}.obj X :=
  let adj := (Over.mapPullbackAdj c).comp (Over.mapPullbackAdj b)
  let Z := cmPrimeLocalConjugateGenericBase D C P p existence geometry X hX
  NatIso.ofComponents
    (fun Y => by
      change ULift (Y.unop ⟶ Z) ≅ ULift ((T).obj Y.unop ⟶ X)
      let a : (Y.unop ⟶ Z) ≃ (Y.unop.obj ⟶ Z.obj) :=
        (ObjectProperty.fullyFaithfulι _).homEquiv
      let d : ((T).obj Y.unop ⟶ X) ≃ (((T).obj Y.unop).obj ⟶ X.obj) :=
        (ObjectProperty.fullyFaithfulι _).homEquiv
      exact (Equiv.ulift.trans
        (a.trans ((adj.homEquiv Y.unop.obj X.obj).symm.trans d.symm))).trans
          Equiv.ulift.symm |>.toIso)
    (by
      intro Y Y' f
      apply ConcreteCategory.hom_ext
      intro g
      apply ULift.ext
      apply ObjectProperty.hom_ext
      exact adj.homEquiv_naturality_left_symm f.unop.hom g.down.hom)

/-- The map of admissible generic bases induced by a map of prime-local schemes. -/
def cmPrimeLocalConjugateGenericMap {X X' : B}
    (hX : Smooth X.obj.hom) (hX' : Smooth X'.obj.hom) (f : X ⟶ X') :
    cmPrimeLocalConjugateGenericBase D C P p existence geometry X hX ⟶
      cmPrimeLocalConjugateGenericBase D C P p existence geometry X' hX' :=
  ObjectProperty.homMk ((G).map f.hom)

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- The identification of points is natural in morphisms of prime-local schemes. -/
theorem cmPrimeLocalConjugateGenericPoints_naturality {X X' : B}
    (hX : Smooth X.obj.hom) (hX' : Smooth X'.obj.hom) (f : X ⟶ X') :
    uliftYoneda.{1}.map (cmPrimeLocalConjugateGenericMap D C P p existence geometry hX hX' f) ≫
        (cmPrimeLocalConjugateGenericPoints D C P p existence geometry X' hX').hom =
      (cmPrimeLocalConjugateGenericPoints D C P p existence geometry X hX).hom ≫
        Functor.whiskerLeft (T).op (uliftYoneda.{1}.map f) := by
  refine NatTrans.ext (funext fun Y => ?_)
  apply ConcreteCategory.hom_ext
  intro g
  apply ULift.ext
  apply ObjectProperty.hom_ext
  exact ((Over.mapPullbackAdj c).comp (Over.mapPullbackAdj b)).homEquiv_naturality_right_symm
    g.down.hom f.hom

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
