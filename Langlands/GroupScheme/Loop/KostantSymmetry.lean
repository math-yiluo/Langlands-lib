import Langlands.GroupScheme.Loop.SectionSymmetry
import Langlands.GroupScheme.Loop.DiscLieTransport
import Langlands.Ngo.TwistedCentralizerStructureProof
import Langlands.Ngo.TwistedCentralizerComparisonProof
import Langlands.Ngo.TwistedRegularComparisonProof

/-! # Local Picard action for the twisted Kostant pair -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Cameral Langlands.Ngo.Local
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u v w z

namespace Langlands.GroupScheme.Loop

open Langlands.GroupScheme.Lie ToralTwist CategoryTheory.CartesianMonoidalCategory

section General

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

/-- The symmetry of the twisted Kostant section from the descended
regular centralizer comparison. -/
def SectionSymmetry.ofKostant (hg : GoodCharacteristic k p.base) :
    SectionSymmetry U.adjointAction K.pair.characteristic K.pair.sectionMap K.regular := by
  have H := twistedCentralizerComparison hg K
  let q := H.choose
  have hq := H.choose_spec
  let r := hq.2.1.exists.choose
  have hr : K.IsCentralizerComparison q r := hq.2.1.exists.choose_spec
  have hJ := twistedCentralizerStructure hg K
  have hB := B.isReductive (p.isConnectedReductive.isReductive.baseChange f)
  have := U.affine
  have := A.affineBase
  refine ⟨?_, K.section_comp, (twistedRegularOrbit hg K).2.1.range_section,
    r, ((twistedRegularComparison hg K).2.2 q hq.1 r hr).1, hq.2.2 r hr,
    hJ.1, hJ.2.1, hJ.2.2.1, hB.isAffineHom, hB.smooth, inferInstance, inferInstance⟩
  have h := K.adjoint (fst B.bundle.X U.X) (snd B.bundle.X U.X)
  rwa [SchemeAction.act, lift_fst_snd, Category.id_comp] at h

end General

namespace CameralFrameMap

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
  {kv : Type u} [Field kv] [Algebra k kv] {D : Type v} [Group D]
  {ρ : EtaleRightTorsor (Spec (CommRingCat.of (PowerSeries kv))) D} {a : D →* P.Aut} {A : ToralTwist (discStructure k kv) ρ a}
  {β : D →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange (discStructure k kv)).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange (discStructure k kv)).obj G)}
  {U : RelativeVector B.bundle}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  {K : KostantPair p e A B V W U χ ε}
  {E : Evaluation A K.centralizer}

variable [Finite k] [FiniteDimensional k kv]
  [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y] [P.IsReduced]

/-- One precision works for all finite extensions and all power series discs
mapping to the resulting test. The conjugator is chosen before the disc. -/
theorem uniform_actionIso (b : P.Base) (hb : GoodCharacteristic k b) (ω : A.Weyl)
    (hn : K.IsCameralEvaluation E) (hE : E.IsRoot) (hg : GoodCharacteristic k p.base)
    (x : Over.mk (𝟙 _) ⟶ A.base.bundle) (hx : GenericallyRegular A x) :
    let s := SectionSymmetry.ofKostant K hg
    ∃ N : ℕ, 1 < N ∧ ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k']
      (c d : Over.mk (discExtensionMap k kv k') ⟶ A.base.bundle),
      c.left = discExtensionMap k kv k' ≫ x.left →
      discReduction k kv k' N ≫ d.left = discReduction k kv k' N ≫ c.left →
      Nonempty (∀ (R : CommRingCat.{u}) (r : Spec (CommRingCat.of (PowerSeries R)) ⟶ _)
        (i : Over.mk r ⟶ Over.mk (discExtensionMap k kv k')),
        Picard.ActionIso (s.action (i ≫ c)) (s.action (i ≫ d))) := by
  have hB := B.isReductive (p.isConnectedReductive.isReductive.baseChange (discStructure k kv))
  have := hB.isAffineHom
  let : ModObj B.bundle.X U.X := U.adjointAction
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  obtain ⟨N, hN, ht⟩ := uniform_lieTransport b hb ω hn hE hg x hx
  refine ⟨N, hN, ?_⟩
  intro k' _ _ _ c d hc hd
  obtain ⟨t⟩ := ht k' c d hc hd
  exact ⟨fun _ _ i => (SectionSymmetry.ofKostant K hg).actionIso
    (LieChart.selfCentralizing_twist B (chart U)) t.toLieTransport i⟩

end CameralFrameMap
end Langlands.GroupScheme.Loop
