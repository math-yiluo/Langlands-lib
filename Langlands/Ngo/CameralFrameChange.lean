import Langlands.Ngo.CameralAgreement
import Langlands.Ngo.CameralPinnedComparison

/-! # Changing the frame in the normalized comparison -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo.Cameral

variable {k : Type u} [Field k]
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {T L : Over S} {c : T ⟶ A.base.bundle} (r : Frame A (.id ρ) c) (d : D)

/-- Return from the frame translated by `d` to the original coordinates. -/
def Frame.back : Frame A (.id ρ) c := r.move ⟨1, d⁻¹⟩

theorem Frame.back_s : ρ.act (r.back d).s (LocallyConstant.const T.left d) = r.s := by
  change ρ.act (ρ.act r.s (LocallyConstant.const _ d⁻¹)) _ = _
  rw [ρ.act_mul, show LocallyConstant.const T.left d⁻¹ * LocallyConstant.const T.left d = 1 by
    ext; simp, ρ.act_one]

theorem Frame.back_restriction {s : ρ.F.obj (op L)} (g : T ⟶ L)
    (h : r.s = ρ.F.map g.op (ρ.act s (LocallyConstant.const L.left d))) :
    (r.back d).s = ρ.F.map g.op s := by
  change ρ.act r.s (LocallyConstant.const _ d⁻¹) = _
  rw [h, ρ.restrict_act, ρ.act_mul]
  change ρ.act _ (LocallyConstant.const T.left d * LocallyConstant.const T.left d⁻¹) = _
  rw [show LocallyConstant.const T.left d * LocallyConstant.const T.left d⁻¹ = 1 by
    ext; simp, ρ.act_one]

theorem Frame.back_x : (r.back d).x = r.x ≫ (Over.pullback f).map
    (toralSpaceTransport k P (a d)).asIso.hom := by
  rw [back, Frame.move_x, weylLift_apply]
  change _ ≫ (Over.pullback f).map (toralSpaceTransport k P (1 * a d⁻¹)⁻¹).asIso.hom = _
  rw [one_mul, map_inv a, inv_inv]

theorem Evaluation.eval_back {M : GroupScheme A.base.bundle.left} (E : Evaluation A M)
    (v : Over.mk c.left ⟶ M.X) (l : X) :
    E.eval (r.back d) v (.ofAdd ((a d).weightEquiv l)) = E.eval r v (.ofAdd l) := by
  rw [Frame.back, E.move, weylLift_apply]
  change E.eval r v (.ofAdd ((1 * a d⁻¹).weightEquiv ((a d).weightEquiv l))) = _
  rw [one_mul, map_inv]
  exact congrArg (fun m => E.eval r v (.ofAdd m)) ((a d).weightEquiv.symm_apply_apply l)

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {p : SplitPinning G} {e : RootPairing.Equiv p.rootDatum P} {β : D →* p.basedRootDatumAut}
  (hβ : ∀ d x, e.weightEquiv ((β d).val.weightEquiv x) = (a d).weightEquiv (e.weightEquiv x))

omit [Finite I] in
include hβ in
private theorem transport_square :
    (toralSpaceTransport k P (a d)).asIso.hom ≫ (toralSpaceIso k e).hom =
      (toralSpaceIso k e).hom ≫ (toralSpaceTransport k p.rootDatum (β d).val).asIso.hom := by
  have he : (toralTransport k P (a d)⁻¹).comp (toralAlgebraEquiv k e).toAlgHom =
      (toralAlgebraEquiv k e).toAlgHom.comp (toralTransport k p.rootDatum (β d).val⁻¹) := by
    apply toralAlgHom_ext
    intro x
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, toralAlgebraEquiv_linear,
      toralTransport_linear]
    change toralLinear k ((a d).weightEquiv.symm (e.weightEquiv x)) =
      toralLinear k (e.weightEquiv ((β d).val.weightEquiv.symm x))
    apply congrArg (toralLinear k)
    rw [LinearEquiv.symm_apply_eq, ← hβ, LinearEquiv.apply_symm_apply]
  change (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (toralTransport k P (a d)⁻¹)).op ≫
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (toralAlgebraEquiv k e).toAlgHom).op =
    (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (toralAlgebraEquiv k e).toAlgHom).op ≫
      (algSpec (CommRingCat.of k)).map
        (CommAlgCat.ofHom (toralTransport k p.rootDatum (β d).val⁻¹)).op
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun t => (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom t).op) he

include hβ in
theorem Frame.back_lift {C : Type u} [CommRing C] [Algebra k C]
    {i : (Over.map f).obj T ≅ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C))}
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] C}
    (hx : ((Over.mapPullbackAdj f).homEquiv T _).symm r.x ≫ (toralSpaceIso k e).hom =
      i.hom ≫ (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom x).op) :
    ((Over.mapPullbackAdj f).homEquiv T _).symm (r.back d).x ≫ (toralSpaceIso k e).hom =
      i.hom ≫ (algSpec (CommRingCat.of k)).map
        (CommAlgCat.ofHom (x.comp (toralTransport k p.rootDatum (β d).val⁻¹))).op := by
  rw [back_x, Adjunction.homEquiv_naturality_right_symm, Category.assoc,
    transport_square d hβ, ← Category.assoc, hx, Category.assoc,
    toralSpaceTransport_hom, ← Functor.map_comp]
  rfl

theorem Frame.back_group {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))} (g : T ⟶ B.bundle.X) :
    ((B.splitGroupFrame (r.back d).s).symm g).left =
      ((B.splitGroupFrame r.s).symm g).left ≫ (p.basedRootDatumAutLift (β d)).asIso.hom.hom.hom.left := by
  have he := B.splitGroupFrame_change (r.back d).s d ((B.splitGroupFrame r.s).symm g)
  rw [back_s, MulEquiv.apply_symm_apply] at he
  exact congrArg Over.Hom.left ((B.splitGroupFrame (r.back d).s).symm_apply_eq.mpr he)

variable {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (b : p.basedRootDatumAut)
  (hε : (toralBaseTransport k p.rootDatum b.val).asIso.hom ≫ ε =
    ε ≫ vectorMap (p.basedRootDatumAutLift b).asIso.hom)
  {j : affinePointFunctor (regularCentralizer (adjointAction G) ε) ⟶ fixed k p.rootDatum}
  (hj : IsComparison p (adjointAction G) ε j)
  (hu : ∀ j', IsComparison p (adjointAction G) ε j' → j' = j)

include hj hu in
theorem comparison_pinned_eval {C : Type u} [CommRing C] [Algebra k C]
    (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] C)
    (z : affinePoints (regularCentralizer (adjointAction G) ε) (testAt p.rootDatum x))
    (l : characterLattice p.torus) :
    Units.map (evaluation p.rootDatum (x.comp (toralTransport k p.rootDatum b.val⁻¹))).toMonoidHom
      ((j.app (turnTest b.val (testAt p.rootDatum x)) (turnPoint b hε _ z)).val
        (.ofAdd (b.val.weightEquiv l))) =
    Units.map (evaluation p.rootDatum x).toMonoidHom
      ((j.app (testAt p.rootDatum x) z).val (.ofAdd l)) := by
  refine (turn_eval b.val x (j.app _ (turnPoint b hε (testAt p.rootDatum x) z)) l).symm.trans ?_
  exact congrArg (fun t : fixedPoints k p.rootDatum (testAt p.rootDatum x) =>
    Units.map (evaluation p.rootDatum x).toMonoidHom (t.val (.ofAdd l)))
    (comparison_pinned b hε j hj hu z)

end Langlands.Ngo.Cameral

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

variable {K E j s} (d : D)
  (hβ : ∀ d x, e.weightEquiv ((β d).val.weightEquiv x) = (a d).weightEquiv (e.weightEquiv x))
  (hc : GoodCharacteristic k p.base) (hj : IsComparison p (adjointAction G) ε j)
  (hu : ∀ j', IsComparison p (adjointAction G) ε j' → j' = j)
  {y : Over.mk c.left ⟶ K.centralizer.X} {v v' : Over.mk c.left ⟶ M.X}

include hβ hc hj hu in
theorem MatchesAt.change [IsAffine T.left] (r : Frame A (.id ρ) c)
    (h : K.MatchesAt j E (r.back d) y v) (h' : K.MatchesAt j E r y v') (l : X) :
    E.eval r v' (.ofAdd l) = E.eval r v (.ofAdd l) := by
  obtain ⟨m, rfl⟩ := e.weightEquiv.surjective l
  have : IsAffine ((Over.map f).obj T).left := inferInstanceAs (IsAffine T.left)
  obtain ⟨C, _, _, i, x, hx⟩ := exists_presentation
    (((Over.mapPullbackAdj f).homEquiv T _).symm r.x ≫ (toralSpaceIso k e).hom)
  obtain ⟨z, hz, hv⟩ := h' C i x hx
  have hε := K.isKostant.pinned K.isCharacteristic hc (β d)
  let x₀ := x.comp (toralTransport k p.rootDatum (β d).val⁻¹)
  let z₀ : affinePoints J (testAt p.rootDatum x₀) := turnPoint (β d) hε (testAt p.rootDatum x) z
  have hz₀ : ((B.splitGroupFrame (r.back d).s).symm (K.groupElement y)).left =
      i.hom.left ≫ underlying (ε := ε) (A := testAt p.rootDatum x₀) z₀ := by
    refine (r.back_group d (K.groupElement y)).trans ?_
    rw [hz, Category.assoc]
    exact congrArg (i.hom.left ≫ ·)
      (underlying_turnPoint (β d) hε (A := testAt p.rootDatum x) z).symm
  have he := h.eval i x₀ (r.back_lift d hβ (i := i) (x := x) hx) z₀ hz₀
    ((β d).val.weightEquiv m)
  have hw := (congrArg (fun n => E.eval (r.back d) v (.ofAdd n)) (hβ d m)).trans
    (E.eval_back r d v (e.weightEquiv m))
  refine (hv m).trans (Eq.trans ?_ (he.symm.trans hw))
  exact congrArg (Units.map i.hom.left.appTop.hom.toMonoidHom)
    (congrArg (Units.map (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom.toMonoidHom)
      (comparison_pinned_eval (β d) hε hj hu x z m).symm)

include hβ hc hj hu in
theorem Agrees.change [IsAffine T.left] (he : E.IsRoot)
    (h : K.Agrees j E s c y v)
    (h' : K.Agrees j E (ρ.act s (LocallyConstant.const T.left d)) c y v') : v' = v := by
  apply he.affine_ext (ρ.act s (LocallyConstant.const T.left d)) c
  intro L _ g r hr
  exact MatchesAt.change d hβ hc hj hu r (h g rfl _ (r.back_restriction d g hr))
    (h' g rfl r hr)

end Langlands.Ngo.ToralTwist.KostantPair
