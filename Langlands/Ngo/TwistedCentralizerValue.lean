import Langlands.Ngo.PinnedCentralizerCoordinates
import Langlands.Ngo.CentralizerFrames
import Langlands.Ngo.EtaleFrameDescent

/-! # Evaluation of the centralizer comparison in outer frames -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo.ToralTwist.KostantPair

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
  {U : RelativeVector B.bundle} {T R : Over S}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)
  (q : (baseChange χ.left).obj (regularCentralizer (adjointAction G) ε) ⟶
    universalCentralizer (adjointAction G))

/-- Compute the comparison with a chosen frame on the test. -/
def valueInFrame (s : ρ.F.obj (op T)) (x : T ⟶ U.X) (g : T ⟶ B.bundle.X)
    (hg : U.adjointAction.act g (x ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
      x ≫ K.pair.characteristic ≫ K.pair.sectionMap) : T ⟶ B.bundle.X :=
  let y := (B.splitLieFrame V W U s).symm x
  let h := (B.splitGroupFrame s).symm g
  B.splitGroupFrame s (sectionAt (adjointAction G) χ ε q y h
    ((K.fixed_frame_iff s y h).mp (by
      rw [show B.splitLieFrame V W U s y = x from Equiv.apply_symm_apply _ _,
        show B.splitGroupFrame s h = g from MulEquiv.apply_symm_apply _ _, hg])))

theorem valueInFrame_frame (s : ρ.F.obj (op T))
    (x : (Over.map f).obj T ⟶ vectorScheme G) (g : (Over.map f).obj T ⟶ G.X)
    (hg : (adjointAction G).act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε) :
    K.valueInFrame q s (B.splitLieFrame V W U s x) (B.splitGroupFrame s g)
      ((K.fixed_frame_iff s x g).mpr hg) =
      B.splitGroupFrame s (sectionAt (adjointAction G) χ ε q x g hg) := by
  simp only [valueInFrame, Equiv.symm_apply_apply, MulEquiv.symm_apply_apply]

theorem valueInFrame_natural (i : R ⟶ T) (s : ρ.F.obj (op T))
    (x : T ⟶ U.X) (g : T ⟶ B.bundle.X)
    (hg : U.adjointAction.act g (x ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
      x ≫ K.pair.characteristic ≫ K.pair.sectionMap)
    (y : R ⟶ U.X) (h : R ⟶ B.bundle.X)
    (hh : U.adjointAction.act h (y ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
      y ≫ K.pair.characteristic ≫ K.pair.sectionMap)
    (hx : i ≫ x = y) (he : i ≫ g = h) :
    i ≫ K.valueInFrame q s x g hg = K.valueInFrame q (ρ.F.map i.op s) y h hh := by
  subst y h
  obtain ⟨x, rfl⟩ := (B.splitLieFrame V W U s).surjective x
  obtain ⟨g, rfl⟩ := (B.splitGroupFrame s).surjective g
  have hg' := (K.fixed_frame_iff s x g).mp hg
  let j := (Over.map f).map i
  have hh' : (adjointAction G).act (j ≫ g) ((j ≫ x) ≫ χ ≫ ε) = (j ≫ x) ≫ χ ≫ ε := by
    rw [Category.assoc, ← SchemeAction.naturality, hg']
  have eq := K.valueInFrame_frame q (ρ.F.map i.op s) (j ≫ x) (j ≫ g) hh'
  dsimp only [j] at eq
  simp only [B.splitLieFrame_natural, B.splitGroupFrame_natural] at eq
  rw [K.valueInFrame_frame q s x g hg', ← B.splitGroupFrame_natural, eq,
    sectionAt_naturality j x g hg' _ _ hh' rfl rfl]

variable (hc : GoodCharacteristic k p.base)
  (hq : IsSectionExtension (adjointAction G) χ ε (lieRegular p (adjointAction G)) q)

include hc hq in
theorem valueInFrame_change (s : ρ.F.obj (op T)) (d : D)
    (x : T ⟶ U.X) (g : T ⟶ B.bundle.X)
    (hg : U.adjointAction.act g (x ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
      x ≫ K.pair.characteristic ≫ K.pair.sectionMap) :
    K.valueInFrame q (ρ.act s (LocallyConstant.const T.left d)) x g hg =
      K.valueInFrame q s x g hg := by
  let t := ρ.act s (LocallyConstant.const T.left d)
  obtain ⟨x, rfl⟩ := (B.splitLieFrame V W U t).surjective x
  obtain ⟨g, rfl⟩ := (B.splitGroupFrame t).surjective g
  have hg' := (K.fixed_frame_iff t x g).mp hg
  obtain ⟨hf, he⟩ := pinned_sectionAt hc K.isCharacteristic K.isKostant hq (β d) x g hg'
  have eq := K.valueInFrame_frame q s _ _ hf
  rw [he] at eq
  rw [K.valueInFrame_frame q t x g hg']
  dsimp only [t]
  simp only [B.splitGroupFrame_change, B.splitLieFrame_change]
  exact eq.symm

theorem fixed_restrict (i : R ⟶ T) (x : T ⟶ U.X) (g : T ⟶ B.bundle.X)
    (hg : U.adjointAction.act g (x ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
      x ≫ K.pair.characteristic ≫ K.pair.sectionMap) :
    U.adjointAction.act (i ≫ g) ((i ≫ x) ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
      (i ≫ x) ≫ K.pair.characteristic ≫ K.pair.sectionMap := by
  rw [Category.assoc, ← SchemeAction.naturality, hg]

include hc hq in
theorem existsUnique_value (x : T ⟶ U.X) (g : T ⟶ B.bundle.X)
    (hg : U.adjointAction.act g (x ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
      x ≫ K.pair.characteristic ≫ K.pair.sectionMap) :
    ∃! y : T ⟶ B.bundle.X, ∀ {R : Over S} (i : R ⟶ T) (s : ρ.F.obj (op R)),
      i ≫ y = K.valueInFrame q s (i ≫ x) (i ≫ g) (K.fixed_restrict i x g hg) := by
  apply ρ.descendValues (fun i s =>
    K.valueInFrame q s (i ≫ x) (i ≫ g) (K.fixed_restrict i x g hg))
  · intro R R' j i s
    exact K.valueInFrame_natural q j s _ _ _ _ _ _ (Category.assoc ..).symm
      (Category.assoc ..).symm
  · intro R i s d
    exact K.valueInFrame_change q hc hq s d _ _ _

end Langlands.Ngo.ToralTwist.KostantPair
