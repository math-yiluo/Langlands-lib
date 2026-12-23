import Langlands.Endoscopy.SimultaneousTransfer.RowKernel
import Langlands.Endoscopy.SimultaneousTransfer.InvariantBorel
import Langlands.GroupScheme.Rational.MaximalTorusFiniteType
import Langlands.GroupScheme.Torus.MaximalSelfCentralizing
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Absolute.ParabolicTransport
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.BaseChangeReflection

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
  {α : G ≅ G} {p : rationalPoints G} (m : RegularModel α p)

local notation "K" => AlgebraicClosure F
local notation "B" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- A maximal torus containing the full twisted centralizer over the ground field. -/
structure EnclosingTorus where
  T : CommGroupScheme (Spec (CommRingCat.of F))
  t : T.toGrp ⟶ G
  maximal : IsMaximalTorus t
  j : m.full ⟶ T
  fac : CommGroupScheme.groupHom j ≫ t = m.i

private theorem geometric_power (hα : FiniteGeometricOuterOrder α) (q : rationalPoints G) :
    ∃ k : ℕ, 0 < k ∧ ∃ x : rationalPoints ((B).obj G),
      (fun e : (B).obj G ≅ (B).obj G => e ≪≫ (B).mapIso (adjointAt α q))^[k] (Iso.refl _) =
        ((B).obj G).innerIso x := by
  obtain ⟨k, hk, x, hx⟩ := adjointPower.exists_inner hα q
  refine ⟨k, hk, x, Eq.trans ?_ hx⟩
  apply Iso.ext
  symm
  change (B).map ((fun e : G ≅ G => e ≪≫ adjointAt α q)^[k] (Iso.refl G)).hom = _
  clear hx hk x
  induction k with
  | zero => exact (B).map_id _
  | succ n ih =>
    rw [Function.iterate_succ_apply', Iso.trans_hom, Functor.map_comp, ih,
      Function.iterate_succ_apply', Iso.trans_hom, Functor.mapIso_hom]

/-- Every maximal torus containing the connected centralizer contains the full one. -/
theorem range_le_maximal (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ G}
    (ht : IsMaximalTorus t) (f : identityComponent m.Z ⟶ T.toGrp)
    (hf : f ≫ t = identityComponentι m.Z ≫ m.i) :
    SubgroupFunctor.range m.i ≤ SubgroupFunctor.range t := by
  have : Mono t.hom.hom := ht.2.1.mono_overHom
  obtain ⟨hsur, hflat, hqc⟩ := fieldExtension_fpqc F K
  apply SubgroupFunctor.le_range_of_baseChange_le (toAlgebraicClosure F) t
  rw [← SubgroupFunctor.range_baseChangeHom, ← SubgroupFunctor.range_baseChangeHom]
  obtain ⟨P, T', b, t', hp, e, d, hb, ht'⟩ := m.semisimple
  obtain ⟨k, hk, x, hx⟩ := geometric_power hα p
  obtain ⟨D⟩ := InvariantBorelDirection.exists_of_inner_power
    hG.baseChange_toAlgebraicClosure hp hb ht' hk hx
  have hr : (endomorphismFixedSubgroup ((B).mapIso (adjointAt α p)).hom).IsRepresentedBy
      ((B).map m.i) := by
    rw [Functor.mapIso_hom, FiniteOrderFixed.endomorphismFixedSubgroup_baseChange]
    exact m.represents.baseChange _
  have : IsCommMonObj m.Z.X := m.commutative
  have : IsCommMonObj ((B).obj m.Z).X :=
    Functor.isCommMonObj_obj (F := Over.pullback (toAlgebraicClosure F)) (M := m.Z.X)
  refine (hr.2.le.trans (D.fixed_le_torus hr)).trans ?_
  have hle := (range_le_endomorphismFixedSubgroup_iff _ _).mpr D.fixed
  let z := hr.liftOfLE D.cochar hle
  have hz : z ≫ (B).map m.i = D.cochar := hr.liftOfLE_comp _ hle
  have : ConnectedSpace (Gm (Spec (CommRingCat.of K))).toGrp.X.left := isSplitTorus_gm.connectedSpace
  let χ := IdentityComponent.factor _ z ≫ (IdentityComponent.baseChangeIso m.Z (algebraMap F K)).inv ≫
    (B).map f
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
  exact SubgroupFunctor.range_le_of_factor (inv r) (by rw [← hr', IsIso.inv_hom_id_assoc])

/-- Extend the connected centralizer over the ground field and recover all components. -/
theorem exists_enclosingTorus (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α) :
    Nonempty m.EnclosingTorus := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have hi : IsClosedSubgroup m.i := by
    obtain ⟨Z, i, hi, hc⟩ := endomorphismFixedSubgroup_isClosedRepresentable (adjointAt α p).hom
    rw [← m.represents.isoOfIsRepresentedBy_hom_comp hi]
    exact (IsClosedSubgroup.of_iso (m.represents.isoOfIsRepresentedBy hi)).comp hc
  let A : CommGroupScheme (Spec (CommRingCat.of F)) :=
    { toGrp := identityComponent m.Z, comm := m.torus.isCommMonObj }
  obtain ⟨T, t, ht, f, hf⟩ := exists_maximalTorus_extension_of_finiteType G (T := A)
    (identityComponentι m.Z ≫ m.i) m.torus ((IdentityComponent.isClosedSubgroup_identityComponentι _).comp hi)
  have : Mono t.hom.hom := ht.2.1.mono_overHom
  have : Mono m.i.hom.hom := m.represents.1
  obtain ⟨j, hj⟩ := SubgroupFunctor.exists_factor_of_range_le (m.range_le_maximal hG hα ht f hf)
  exact ⟨⟨T, t, ht, Additive.ofMul j, hj⟩⟩

theorem throughTorus (hG : IsConnectedReductive G) (hα : FiniteGeometricOuterOrder α) :
    m.ThroughTorus := by
  obtain ⟨E⟩ := m.exists_enclosingTorus hG hα
  exact ⟨E.T, E.maximal.1, E.j, E.t, E.fac⟩

end Langlands.Endoscopy.SimultaneousTransfer.RegularModel
