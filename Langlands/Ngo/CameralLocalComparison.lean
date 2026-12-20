import Langlands.Ngo.CameralAgreement
import Langlands.Ngo.CameralFactorization

/-! # Comparison on a framed affine test -/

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
  {c : T ⟶ A.base.bundle} (s : ρ.F.obj (op T))

local notation "J" => regularCentralizer (adjointAction G) ε

open FixedChart

variable [IsAffine T.left]

theorem agrees_of_chart (y : Over.mk c.left ⟶ K.centralizer.X) (v : Over.mk c.left ⟶ M.X)
    (z : affinePoints J (pinnedTest e s c))
    (hz : ((B.splitGroupFrame s).symm (K.groupElement y)).left =
      T.left.toSpecΓ ≫ underlying (ε := ε) (A := pinnedTest e s c) z)
    (hv : E.chart s c v = (pinned_over e s c).points (j.app (pinnedTest e s c) z)) :
    K.Agrees j E s c y v := by
  intro L g b hb r hr C _ _ i x hx
  subst b
  let l := pinnedMap e s g r i x hr hx
  refine ⟨(affinePointFunctor J).map l z, ?_, fun m => ?_⟩
  · have hy : K.groupElement (overParameter g rfl ≫ y) = g ≫ K.groupElement y :=
      Fibre.point_natural U.adjointAction K.pair.sectionMap c y (c' := g ≫ c) g
        (overParameter g rfl) rfl
    have h₁ : (B.splitGroupFrame r.s).symm (K.groupElement (overParameter g rfl ≫ y)) =
        (Over.map f).map g ≫ (B.splitGroupFrame s).symm (K.groupElement y) := by
      apply (B.splitGroupFrame r.s).symm_apply_eq.mpr
      rw [hr, B.splitGroupFrame_natural, MulEquiv.apply_symm_apply, hy]
    refine (congrArg Over.Hom.left h₁).trans ?_
    change g.left ≫ ((B.splitGroupFrame s).symm (K.groupElement y)).left = _
    rw [hz, ← Category.assoc]
    refine (congrArg (· ≫ underlying (ε := ε) (A := pinnedTest e s c) z)
      (pinnedMap_spec e s g r hr i x hx)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg (i.hom.left ≫ ·) (underlying_map (ε := ε) l z).symm
  · refine (E.chart_spec s c v g r hr (e.weightEquiv m)).trans ?_
    refine (congrArg (fun t : fixedPoints k P (test s c) =>
        Units.map (joint s g r hr).toMonoidHom (t.val (.ofAdd (e.weightEquiv m)))) hv).trans ?_
    refine (eval_pinned e s g r hr i x hx (j.app (pinnedTest e s c) z) m).trans ?_
    exact congrArg (fun t : fixedPoints k p.rootDatum (testAt p.rootDatum x) =>
      Units.map i.hom.left.appTop.hom.toMonoidHom
        (Units.map (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom.toMonoidHom
          (Units.map (evaluation p.rootDatum x).toMonoidHom (t.val (.ofAdd m)))))
      (ConcreteCategory.congr_hom (j.naturality l) z).symm

theorem exists_local_comparison (he : E.IsRoot)
    (hj : ∃ t : affinePointFunctor J ≅ rootFunctor k p.rootDatum,
      t.hom ≫ inclusion k p.rootDatum = j)
    (w : (Over.mk c.left ⟶ K.centralizer.X) ≃* affinePoints J (pinnedTest e s c))
    (hw : ∀ y, ((B.splitGroupFrame s).symm (K.groupElement y)).left =
      T.left.toSpecΓ ≫ underlying (ε := ε) (A := pinnedTest e s c) (w y)) :
    ∃ t : (Over.mk c.left ⟶ K.centralizer.X) ≃* (Over.mk c.left ⟶ M.X),
      ∀ y, K.Agrees j E s c y (t y) := by
  let F := (pinned_over e s c).points.comp ((j.app (pinnedTest e s c)).hom.comp w.toMonoidHom)
  have h := (factor_iso_iff j).mp hj (pinnedTest e s c)
  have hinj : Function.Injective F :=
    (pinned_over e s c).pointsEquiv.injective.comp (h.1.comp w.injective)
  have him (t : fixedPoints k P (test s c)) : (∃ y, F y = t) ↔ ∃ v, E.chart s c v = t := by
    obtain ⟨u, rfl⟩ := (pinned_over e s c).pointsEquiv.surjective t
    refine Iff.trans ?_ (he.chart_image s c _).symm
    refine Iff.trans ?_ ((pinned_over e s c).mem_iff u).symm
    refine Iff.trans ?_ (h.2 u).symm
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨w y, (pinned_over e s c).pointsEquiv.injective hy⟩
    · rintro ⟨a, ha⟩
      exact ⟨w.symm a, congrArg (pinned_over e s c).points
        ((congrArg (j.app (pinnedTest e s c)) (w.apply_symm_apply a)).trans ha)⟩
  obtain ⟨t, ht⟩ := equiv_of_image F (E.chart s c) hinj (he.chart_injective s c) him
  exact ⟨t, fun y => K.agrees_of_chart j E s y (t y) (w y) (hw y) (ht y)⟩

end Langlands.Ngo.ToralTwist.KostantPair
