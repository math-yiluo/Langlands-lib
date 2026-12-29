import Langlands.Endoscopy.SimultaneousTransfer.CentralizerTorus
import Langlands.Endoscopy.SimultaneousTransfer.InvariantBorelExistence

/-! # A maximal torus enclosing a strongly regular centralizer, preserved geometrically

Labesse, *Stable twisted trace formula: elliptic terms* (2004), Lemma II.1.1 and the
proof of Proposition III.3.4: for a strongly regular semisimple `p α`, the full
centralizer lies in a maximal torus over the ground field whose geometric fibre is the
torus of a Borel pair preserved by `Ad(p α)`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.RegularModel
open Langlands.GroupScheme

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {p : rationalPoints G}

local notation "K" => AlgebraicClosure F
local notation "B" => GroupScheme.baseChange (toAlgebraicClosure F)

variable (α p) in
/-- A maximal torus `t` over the ground field and a Borel pair `(b, t')` over the
algebraic closure, preserved by `Ad(p α)`, such that `t'` and the base change of `t`
have the same image and the full geometric centralizer of `p α` lies in that image. -/
structure PreservedEnclosingTorus where
  T : CommGroupScheme (Spec (CommRingCat.of F))
  t : T.toGrp ⟶ G
  maximal : IsMaximalTorus t
  borel : GroupScheme (Spec (CommRingCat.of K))
  torus : CommGroupScheme (Spec (CommRingCat.of K))
  b : borel ⟶ (B).obj G
  t' : torus.toGrp ⟶ (B).obj G
  pair : IsBorelPair b t'
  e : borel ≅ borel
  d : torus.toGrp ≅ torus.toGrp
  preservesBorel : b ≫ ((B).mapIso (adjointAt α p)).hom = e.hom ≫ b
  preservesTorus : t' ≫ ((B).mapIso (adjointAt α p)).hom = d.hom ≫ t'
  range_eq : SubgroupFunctor.range ((B).map t) = SubgroupFunctor.range t'
  fixed_le : endomorphismFixedSubgroup ((B).mapIso (adjointAt α p)).hom ≤
    SubgroupFunctor.range t'

/-- The variant of `exists_enclosingTorus` that replaces the finite outer order of `α`
by the existence of invariant regular cocharacters for all automorphisms preserving a
Borel pair, and also records the preserved Borel pair. -/
theorem exists_preservedEnclosingTorus (m : RegularModel α p)
    (hP1 : InvariantBorelExistenceStatement.{u}) (hG : IsConnectedReductive G) :
    Nonempty (PreservedEnclosingTorus α p) := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have hi : IsClosedSubgroup m.i := by
    obtain ⟨Z, i, hi, hc⟩ := endomorphismFixedSubgroup_isClosedRepresentable (adjointAt α p).hom
    rw [← m.represents.isoOfIsRepresentedBy_hom_comp hi]
    exact (IsClosedSubgroup.of_iso (m.represents.isoOfIsRepresentedBy hi)).comp hc
  let A : CommGroupScheme (Spec (CommRingCat.of F)) :=
    { toGrp := identityComponent m.Z, comm := m.torus.isCommMonObj }
  obtain ⟨T, t, ht, f, hf⟩ := exists_maximalTorus_extension_of_finiteType G (T := A)
    (identityComponentι m.Z ≫ m.i) m.torus
    ((IdentityComponent.isClosedSubgroup_identityComponentι _).comp hi)
  have : Mono t.hom.hom := ht.2.1.mono_overHom
  obtain ⟨P, T', b, t', hp, e, d, hb, ht'⟩ := m.semisimple
  obtain ⟨D⟩ := hP1 ((B).mapIso (adjointAt α p)) e d hG.baseChange_toAlgebraicClosure hp hb ht'
  have hr : (endomorphismFixedSubgroup ((B).mapIso (adjointAt α p)).hom).IsRepresentedBy
      ((B).map m.i) := by
    rw [Functor.mapIso_hom, FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
    exact m.represents.baseChange _
  have : IsCommMonObj m.Z.X := m.commutative
  have : IsCommMonObj ((B).obj m.Z).X :=
    Functor.isCommMonObj_obj (F := Over.pullback (toAlgebraicClosure F)) (M := m.Z.X)
  have hfix := D.fixed_le_torus hr
  have hle := (range_le_endomorphismFixedSubgroup_iff _ _).mpr D.fixed
  let z := hr.liftOfLE D.cochar hle
  have hz : z ≫ (B).map m.i = D.cochar := hr.liftOfLE_comp _ hle
  have : ConnectedSpace (Gm (Spec (CommRingCat.of K))).toGrp.X.left :=
    isSplitTorus_gm.connectedSpace
  let χ := IdentityComponent.factor _ z ≫
    (IdentityComponent.baseChangeIso m.Z (algebraMap F K)).inv ≫ (B).map f
  have hχ : χ ≫ (B).map t = D.cochar := by
    dsimp only [χ]
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, hf, Functor.map_comp,
      ← Category.assoc (IdentityComponent.baseChangeIso _ _).inv,
      IdentityComponent.baseChangeIso_inv_comp, ← Category.assoc,
      IdentityComponent.factor_identityComponentι, hz]
  let TK := (CommGroupScheme.baseChange (toAlgebraicClosure F)).obj T
  have hmax : IsMaximalTorus (T := TK) ((B).map t) :=
    isMaximalTorus_baseChange_of_torusCentralizer_eq K ht.1 ht.2.1
      (maximalTorusCentralizer F G hG T t ht)
  have hsub : SubgroupFunctor.range ((B).map t) ≤ Dynamic.centralizer D.cochar := by
    rw [← maximalTorusCentralizer K _ hG.baseChange_toAlgebraicClosure TK _ hmax, ← hχ]
    exact torusCentralizer_le_dynamicCentralizer (T := TK) _ χ
  let r := D.torus.liftOfLE ((B).map t) hsub
  have hr' : r ≫ t' = (B).map t := D.torus.liftOfLE_comp _ hsub
  have : IsIso r := hmax.2.2 T' t' r hp.2.1.1 hp.2.1.2.1 hr'
  exact ⟨⟨T, t, ht, P, T', b, t', hp, e, d, hb, ht',
    le_antisymm (SubgroupFunctor.range_le_of_factor r hr')
      (SubgroupFunctor.range_le_of_factor (inv r) (by rw [← hr', IsIso.inv_hom_id_assoc])),
    hfix⟩⟩

end Langlands.Endoscopy.SimultaneousTransfer.RegularModel
