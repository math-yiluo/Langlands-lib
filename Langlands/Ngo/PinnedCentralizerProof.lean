import Langlands.Ngo.PinnedCentralizer
import Langlands.Ngo.PinnedKostantProof
import Langlands.Ngo.TwistedCentralizerActionProof
import Langlands.Ngo.TwistedRegularGerbeProof
import Langlands.Ngo.TwistedCentralizerDilationProof
import Langlands.Ngo.TwistedCentralizerBaseChangeProof
import Langlands.Ngo.ToralTwistDilationProof

/-! # Uniform construction of the regular centralizer on pinned forms -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.SchemeAction
open Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.ActionStabilizer.Scaling
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo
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
  (q : (baseChange χ.left).obj (regularCentralizer (adjointAction G) ε) ⟶
    universalCentralizer (adjointAction G))

set_option maxHeartbeats 1500000 in
/-- For any prescribed split comparison extending transport, all the twisted
structures can be realized on a single comparison. -/
theorem exists_centralizer (hc : GoodCharacteristic k p.base)
    (hq : IsSectionExtension (adjointAction G) χ ε (lieRegular p (adjointAction G)) q) :
    Nonempty (K.Centralizer q) := by
  obtain ⟨_, _, _, _, uq, _⟩ := regularCentralizerComparison k G p hc (adjointAction G)
    (vectorActions G).adjoint_spec χ K.isCharacteristic ε K.isKostant
  obtain ⟨q', hq', r, hr, he, ht⟩ := twistedCentralizerAction hc K
  have eq := uq.unique hq' hq
  subst q'
  obtain ⟨hs, hi⟩ := (twistedRegularComparison hc K).2.2 q hq r hr
  have ur := (twistedCentralizerUniqueness hc K).2.2.1
  obtain ⟨ha, hj, hm, _⟩ := twistedCentralizerStructure hc K
  obtain ⟨hg, hu, hε, hn, ⟨hcoh⟩⟩ := twistedRegularGerbe hc K
  obtain ⟨δ⟩ := (toralDilation k _ _ _ P).1
  obtain ⟨E⟩ := toralTwistDilation k P f ρ a A δ
  obtain ⟨L⟩ := B.exists_lieDilation V W U
  let C := TwistedGroup.pinnedPrincipal p β B
  obtain ⟨_, _, _, _, r', ⟨hs', hσ, hsq⟩, _⟩ := twistedCentralizerDilation hc K E L C
  have er := ur.unique hs' hs
  subst r'
  obtain ⟨σ, hσ, _⟩ := hσ
  exact ⟨⟨ha, hj, hm, r, hr, hs, fun _ h => ur.unique h hs, he, hi, ht,
    hg, hu, hε, hn, hcoh, δ, E, L, C, σ, hσ, hsq σ hσ⟩⟩

variable {K q}

/-- The unique comparison in a second realization agrees with the original
one on the pullback charts, as both have the same split comparison. -/
theorem Centralizer.pullback (H : K.Centralizer q)
    {S' : Scheme.{u}} (j : S' ⟶ S)
    {A' : ToralTwist (j ≫ f) (ρ.pullback j) a}
    {B' : TwistedGroup (ρ.pullback j) (((GroupScheme.baseChange (j ≫ f)).mapAut G).comp
      (p.basedRootDatumAutLift.comp β))}
    {W' : RelativeVector ((GroupScheme.baseChange (j ≫ f)).obj G)}
    {U' : RelativeVector B'.bundle} {K' : KostantPair p e A' B' V W' U' χ ε}
    (H' : K'.Centralizer q) (L : BaseChangeCharts j K K')
    {T : Over S'} (x : (Over.map j).obj T ⟶ U.X) (g : (Over.map j).obj T ⟶ B.bundle.X)
    (hg : U.adjointAction.act g (x ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
      x ≫ K.pair.characteristic ≫ K.pair.sectionMap) :
    let y := overPoints j L.lieIso x
    let h := overPoints j L.groupIso g
    ∃ hh : U'.adjointAction.act h (y ≫ K'.pair.characteristic ≫ K'.pair.sectionMap) =
        y ≫ K'.pair.characteristic ≫ K'.pair.sectionMap,
      sectionAt U'.adjointAction K'.pair.characteristic K'.pair.sectionMap H'.comparison y h hh =
        overPoints j L.groupIso (sectionAt U.adjointAction K.pair.characteristic
          K.pair.sectionMap H.comparison x g hg) :=
  ⟨L.fixed x g hg, L.comparison H.frame H'.frame x g hg⟩

end ToralTwist.KostantPair

set_option maxHeartbeats 1500000 in
/-- Construct the split comparison before any choice of base, and descend
it together with the neutralization, twisting and dilation. -/
theorem pinnedCentralizer : PinnedCentralizerStatement.{u} := by
  intro k _ D hk
  have hc := (goodCharacteristic_split_iff k D).mpr hk
  obtain ⟨χ, ε, hχ, hε, h⟩ := pinnedKostant k D hk
  obtain ⟨_, _, _, _, ⟨q, hq, _⟩, _⟩ := regularCentralizerComparison k (splitGroup D k)
    (splitPinning D k) hc (adjointAction (splitGroup D k)) (vectorActions _).adjoint_spec χ hχ ε hε
  refine ⟨χ, ε, q, hχ, hε, hq, ?_⟩
  intro S f ρ
  obtain ⟨ha, hb, hK⟩ := h f ρ
  exact ⟨ha, hb, fun A B => ⟨hK A B, fun K =>
    K.pair.exists_centralizer (β := (splitOuterEquiv D k).toMonoidHom) q hc hq⟩⟩

end Langlands.Ngo
