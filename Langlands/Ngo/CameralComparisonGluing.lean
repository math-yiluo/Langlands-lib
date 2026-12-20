import Langlands.Ngo.CameralFrameChange
import Langlands.Ngo.CameralLocalComparison
import Langlands.Ngo.FramedGroupIso

/-! # Descent of the normalized cameral comparison -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo.ToralTwist.KostantPair
open Cameral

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
  {U : RelativeVector B.bundle} {T L : Over S}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)
  (j : affinePointFunctor (regularCentralizer (adjointAction G) ε) ⟶ fixed k p.rootDatum)
  {M : GroupScheme A.base.bundle.left} (E : Evaluation A M)
  (hj : IsComparison p (adjointAction G) ε j)
  (hu : ∀ j', IsComparison p (adjointAction G) ε j' → j' = j)

include hj hu in
theorem isCameralEvaluation_iff (d : K.centralizer ≅ M) :
    K.IsCameralEvaluation (E.precomp d.hom) ↔
    ∀ {T : Over S} [IsAffine T.left] (s : ρ.F.obj (op T)) (c : T ⟶ A.base.bundle)
      (y : Over.mk c.left ⟶ K.centralizer.X), K.Agrees j E s c y (y ≫ d.hom.hom.hom) := by
  constructor
  · rintro ⟨j', hj', h⟩
    have he := hu j' hj'
    subst j'
    intro T _ s c y L g b hb r _
    rw [← Category.assoc]
    exact fun C _ _ i x hx => h r C i x hx (overParameter g hb ≫ y)
  · intro h
    refine ⟨j, hj, ?_⟩
    intro T c r C _ _ i x hx y
    have : IsAffine T.left := IsAffine.of_isIso i.hom.left
    exact Agrees.self r (h r.s c y) C i x hx

include hj hu in
theorem comparison_of_local (hc : GoodCharacteristic k p.base)
    (hβ : ∀ d x, e.weightEquiv ((β d).val.weightEquiv x) = (a d).weightEquiv (e.weightEquiv x))
    (he : E.IsRoot)
    (hloc : ∀ {T : Over S} [IsAffine T.left] (s : ρ.F.obj (op T)) (c : T ⟶ A.base.bundle),
      ∃ t : (Over.mk c.left ⟶ K.centralizer.X) ≃* (Over.mk c.left ⟶ M.X),
        ∀ y, K.Agrees j E s c y (t y)) :
    ∃! d : K.centralizer ≅ M, K.IsCameralEvaluation (E.precomp d.hom) := by
  let m {T : Over S} [IsAffine T.left] (s : ρ.F.obj (op T)) (c : T ⟶ A.base.bundle) :=
    (hloc s c).choose
  have hm {T : Over S} [IsAffine T.left] (s : ρ.F.obj (op T)) (c : T ⟶ A.base.bundle)
      (y : Over.mk c.left ⟶ K.centralizer.X) : K.Agrees j E s c y (m s c y) :=
    (hloc s c).choose_spec y
  have hn {T L : Over S} [IsAffine T.left] [IsAffine L.left] (i : L ⟶ T)
      (s : ρ.F.obj (op T)) (c : T ⟶ A.base.bundle) (y : Over.mk c.left ⟶ K.centralizer.X) :
      m (ρ.F.map i.op s) (i ≫ c) (overParameter i rfl ≫ y) = overParameter i rfl ≫ m s c y :=
    Agrees.unique he (hm _ _ _) (Agrees.restrict (hm s c y) i)
  have hd {T : Over S} [IsAffine T.left] (s : ρ.F.obj (op T)) (d : D)
      (c : T ⟶ A.base.bundle) (y : Over.mk c.left ⟶ K.centralizer.X) :
      m (ρ.act s (LocallyConstant.const T.left d)) c y = m s c y :=
    Agrees.change d hβ hc hj hu he (hm s c y) (hm _ c y)
  obtain ⟨d, h, uniq⟩ := ρ.framedGroupIso (C := A.base.bundle) (M := K.centralizer) (N := M) m hn hd
  refine ⟨d, (K.isCameralEvaluation_iff j E hj hu d).mpr ?_, ?_⟩
  · intro T _ s c y
    rw [h s c y]
    exact hm s c y
  · intro d' hd'
    apply uniq d'
    intro T _ s c y
    exact Agrees.unique he ((K.isCameralEvaluation_iff j E hj hu d').mp hd' s c y) (hm s c y)

end Langlands.Ngo.ToralTwist.KostantPair
