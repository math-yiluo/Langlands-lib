import Langlands.Ngo.KostantBaseChangeLaws
import Langlands.Ngo.TwistedCentralizerValue

/-! # The centralizer comparison commutes with arbitrary change of base -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo
namespace ToralTwist.KostantPair.BaseChangeCharts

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
variable {K j K'} (L : BaseChangeCharts j K K') {T : Over S'}
  {q : (baseChange χ.left).obj (regularCentralizer (adjointAction G) ε) ⟶
    universalCentralizer (adjointAction G)}
  {r : (baseChange K.pair.characteristic.left).obj (fibreGroup U.adjointAction
      K.pair.sectionMap) ⟶ stabilizerGroup U.adjointAction}
  {r' : (baseChange K'.pair.characteristic.left).obj (fibreGroup U'.adjointAction
      K'.pair.sectionMap) ⟶ stabilizerGroup U'.adjointAction}

theorem fixed (x : (Over.map j).obj T ⟶ U.X) (g : (Over.map j).obj T ⟶ B.bundle.X)
    (hg : U.adjointAction.act g (x ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
      x ≫ K.pair.characteristic ≫ K.pair.sectionMap) :
    U'.adjointAction.act (overPoints j L.groupIso g)
      (overPoints j L.lieIso x ≫ K'.pair.characteristic ≫ K'.pair.sectionMap) =
        overPoints j L.lieIso x ≫ K'.pair.characteristic ≫ K'.pair.sectionMap := by
  erw [← Category.assoc, L.characteristic, L.sectionMap, Category.assoc, ← L.act, hg]

private theorem framed (hr : K.IsCentralizerComparison q r) (hr' : K'.IsCentralizerComparison q r')
    (s : (ρ.pullback j).F.obj (op T))
    (x : (Over.map j).obj T ⟶ U.X) (g : (Over.map j).obj T ⟶ B.bundle.X)
    (hg : U.adjointAction.act g (x ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
      x ≫ K.pair.characteristic ≫ K.pair.sectionMap) :
    sectionAt U'.adjointAction K'.pair.characteristic K'.pair.sectionMap r'
      (overPoints j L.lieIso x) (overPoints j L.groupIso g) (L.fixed x g hg) =
      overPoints j L.groupIso (sectionAt U.adjointAction K.pair.characteristic
        K.pair.sectionMap r x g hg) := by
  obtain ⟨x, rfl⟩ := (B.splitLieFrame V W U (T := (Over.map j).obj T) s).surjective x
  obtain ⟨g, rfl⟩ := (B.splitGroupFrame (T := (Over.map j).obj T) s).surjective g
  let i := (Over.mapComp j f).hom.app T
  have hu := (K.fixed_frame_iff s x g).mp hg
  have hv : (adjointAction G).act (i ≫ g) ((i ≫ x) ≫ χ ≫ ε) = (i ≫ x) ≫ χ ≫ ε := by
    rw [Category.assoc, ← SchemeAction.naturality, hu]
  have hn := sectionAt_naturality (f := q) i x g hu _ _ hv rfl rfl
  rw [hr s x g hu, L.group_frame s (sectionAt (adjointAction G) χ ε q x g hu), hn]
  have hf := hr' s _ _ hv
  have h := L.fixed _ _ hg
  rw [L.group_frame s, L.lie_frame s] at h
  have h₁ := sectionAt_naturality (f := r') (𝟙 T) _ _ (L.fixed _ _ hg) _ _ h
    ((Category.id_comp _).trans (L.lie_frame s x)) ((Category.id_comp _).trans (L.group_frame s g))
  rw [Category.id_comp] at h₁
  exact h₁.trans hf

theorem comparison (hr : K.IsCentralizerComparison q r) (hr' : K'.IsCentralizerComparison q r')
    (x : (Over.map j).obj T ⟶ U.X) (g : (Over.map j).obj T ⟶ B.bundle.X)
    (hg : U.adjointAction.act g (x ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
      x ≫ K.pair.characteristic ≫ K.pair.sectionMap) :
    sectionAt U'.adjointAction K'.pair.characteristic K'.pair.sectionMap r'
      (overPoints j L.lieIso x) (overPoints j L.groupIso g) (L.fixed x g hg) =
      overPoints j L.groupIso (sectionAt U.adjointAction K.pair.characteristic
        K.pair.sectionMap r x g hg) := by
  apply (ρ.pullback j).hom_ext
  intro R i s
  have h := K.fixed_restrict ((Over.map j).map i) x g hg
  rw [sectionAt_naturality i _ _ (L.fixed x g hg) _ _ (L.fixed _ _ h)
    (overPoints_natural j L.lieIso i x) (overPoints_natural j L.groupIso i g),
    overPoints_natural, sectionAt_naturality ((Over.map j).map i) x g hg _ _ h rfl rfl]
  exact L.framed hr hr' s _ _ h

theorem compatible (hc : GoodCharacteristic k p.base) : L.Compatible :=
  ⟨L.mul, L.act, L.characteristic, L.sectionMap, L.opens hc,
    fun _ _ _ hr hr' _ x g hg => ⟨L.fixed x g hg, L.comparison hr hr' x g hg⟩⟩

end ToralTwist.KostantPair.BaseChangeCharts

theorem twistedCentralizerBaseChange : TwistedCentralizerBaseChangeStatement.{u,v,w,z} := by
  intro k _ G _ p hc X _ I _ Y _ P e S f D _ ρ a A β B V W U χ ε K S' j A' B' W' U' K'
  obtain ⟨L, _, hL⟩ := K.existsUnique_charts j K'
  exact ⟨L, L.compatible hc, fun L' _ => hL L' trivial⟩

end Langlands.Ngo
