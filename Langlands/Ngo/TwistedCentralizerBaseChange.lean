import Langlands.Ngo.TwistedRegularOrbit
import Langlands.Ngo.TwistedCentralizerComparison

/-! # Base change of a Kostant pair and its centralizer comparison -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo

/-- The point bijection associated to a pullback isomorphism over `j`. -/
def overPoints {S S' : Scheme.{u}} (j : S' ⟶ S) {Y : Over S} {Z T : Over S'}
    (e : (Over.pullback j).obj Y ≅ Z) : ((Over.map j).obj T ⟶ Y) ≃ (T ⟶ Z) :=
  ((Over.mapPullbackAdj j).homEquiv T Y).trans (Iso.homCongr (Iso.refl T) e)

namespace ToralTwist.KostantPair

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {β : D →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)
  {S' : Scheme.{u}} (j : S' ⟶ S)
  {A' : ToralTwist (j ≫ f) (ρ.pullback j) a}
  {B' : TwistedGroup (ρ.pullback j) (((GroupScheme.baseChange (j ≫ f)).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {W' : RelativeVector ((GroupScheme.baseChange (j ≫ f)).obj G)}
  {U' : RelativeVector B'.bundle} (K' : KostantPair p e A' B' V W' U' χ ε)

/-- Isomorphisms for the ambient group, Lie scheme and invariant base,
normalized using the same split points in every pulled back frame. -/
structure BaseChangeCharts (K : KostantPair p e A B V W U χ ε)
    (K' : KostantPair p e A' B' V W' U' χ ε) where
  groupIso : (Over.pullback j).obj B.bundle.X ≅ B'.bundle.X
  lieIso : (Over.pullback j).obj U.X ≅ U'.X
  baseIso : (Over.pullback j).obj A.base.bundle ≅ A'.base.bundle
  group_frame {T : Over S'} (s : (ρ.pullback j).F.obj (op T))
    (g : (Over.map f).obj ((Over.map j).obj T) ⟶ G.X) :
    overPoints j groupIso (B.splitGroupFrame (T := (Over.map j).obj T) s g) =
      B'.splitGroupFrame s ((Over.mapComp j f).hom.app T ≫ g)
  lie_frame {T : Over S'} (s : (ρ.pullback j).F.obj (op T))
    (x : (Over.map f).obj ((Over.map j).obj T) ⟶ vectorScheme G) :
    overPoints j lieIso (B.splitLieFrame V W U (T := (Over.map j).obj T) s x) =
      B'.splitLieFrame V W' U' s ((Over.mapComp j f).hom.app T ≫ x)
  base_frame {T : Over S'} (s : (ρ.pullback j).F.obj (op T))
    (c : (Over.map f).obj ((Over.map j).obj T) ⟶ toralBase k p.rootDatum) :
    overPoints j baseIso (A.splitBaseFrame p e (T := (Over.map j).obj T) s c) =
      A'.splitBaseFrame p e s ((Over.mapComp j f).hom.app T ≫ c)

/-- Compatibility on all test schemes, including those with no global frame. -/
def BaseChangeCharts.Compatible (L : BaseChangeCharts j K K') : Prop :=
  (∀ {T : Over S'} (g h : (Over.map j).obj T ⟶ B.bundle.X),
    overPoints j L.groupIso (g * h) = overPoints j L.groupIso g * overPoints j L.groupIso h) ∧
  (∀ {T : Over S'} (g : (Over.map j).obj T ⟶ B.bundle.X) (x : (Over.map j).obj T ⟶ U.X),
    overPoints j L.lieIso (U.adjointAction.act g x) =
      U'.adjointAction.act (overPoints j L.groupIso g) (overPoints j L.lieIso x)) ∧
  (∀ {T : Over S'} (x : (Over.map j).obj T ⟶ U.X),
    overPoints j L.lieIso x ≫ K'.pair.characteristic =
      overPoints j L.baseIso (x ≫ K.pair.characteristic)) ∧
  (∀ {T : Over S'} (c : (Over.map j).obj T ⟶ A.base.bundle),
    overPoints j L.baseIso c ≫ K'.pair.sectionMap =
      overPoints j L.lieIso (c ≫ K.pair.sectionMap)) ∧
  (∀ {T : Over S'} (x : (Over.map j).obj T ⟶ U.X),
    (overPoints j L.lieIso x).left ⁻¹ᵁ K'.regular = x.left ⁻¹ᵁ K.regular ∧
    (overPoints j L.lieIso x).left ⁻¹ᵁ K'.regularSemisimple = x.left ⁻¹ᵁ K.regularSemisimple) ∧
  ∀ q r r', K.IsCentralizerComparison q r → K'.IsCentralizerComparison q r' →
    ∀ {T : Over S'} (x : (Over.map j).obj T ⟶ U.X) (g : (Over.map j).obj T ⟶ B.bundle.X)
      (hg : U.adjointAction.act g (x ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
        x ≫ K.pair.characteristic ≫ K.pair.sectionMap),
    let y := overPoints j L.lieIso x
    let h := overPoints j L.groupIso g
    ∃ hh : U'.adjointAction.act h (y ≫ K'.pair.characteristic ≫ K'.pair.sectionMap) =
        y ≫ K'.pair.characteristic ≫ K'.pair.sectionMap,
      sectionAt U'.adjointAction K'.pair.characteristic K'.pair.sectionMap r' y h hh =
        overPoints j L.groupIso (sectionAt U.adjointAction K.pair.characteristic
          K.pair.sectionMap r x g hg)

end ToralTwist.KostantPair

/-- The framed pullback is unique and transports the regular opens, the
Kostant pair and the centralizer comparison over an arbitrary base change. -/
def TwistedCentralizerBaseChangeStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G}, GoodCharacteristic k p.base →
  ∀ {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
    {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
    {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
    {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
    {β : D →* p.basedRootDatumAut}
    {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
      (p.basedRootDatumAutLift.comp β))}
    {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
    {U : RelativeVector B.bundle}
    {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
    (K : ToralTwist.KostantPair p e A B V W U χ ε)
    {S' : Scheme.{u}} (j : S' ⟶ S)
    {A' : ToralTwist (j ≫ f) (ρ.pullback j) a}
    {B' : TwistedGroup (ρ.pullback j) (((GroupScheme.baseChange (j ≫ f)).mapAut G).comp
      (p.basedRootDatumAutLift.comp β))}
    {W' : RelativeVector ((GroupScheme.baseChange (j ≫ f)).obj G)}
    {U' : RelativeVector B'.bundle} (K' : ToralTwist.KostantPair p e A' B' V W' U' χ ε),
    ∃! L : ToralTwist.KostantPair.BaseChangeCharts j K K', L.Compatible

end Langlands.Ngo
