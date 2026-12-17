import Langlands.Ngo.Counting.LatticeGroup
import Langlands.Ngo.Counting.LatticeOrbitProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.NeutralPointsProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointComponentsProof
import Langlands.AlgebraicGeometry.Picard.FieldGroupOpenSubgroupClosedProof
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! # Comparison of groups under a discrete quotient -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory
open Langlands.AlgebraicGeometry.PointTopology

universe u

namespace LatticeGroup

variable {k : Type u} [Field k]

/-- An open set containing every geometric point over the fixed algebraic closure
contains every scheme point. -/
private theorem open_eq_univ {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (U : Set X) (ho : IsOpen U)
    (h : ∀ a : Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ X,
      a ≫ p = Spec.algebraMap k (AlgebraicClosure k) → Set.range a ⊆ U) : U = Set.univ := by
  let b := Spec.algebraMap k (AlgebraicClosure k)
  let f := pullback.fst p b
  let g := pullback.snd p b
  have : JacobsonSpace (pullback p b : Scheme.{u}) := LocallyOfFiniteType.jacobsonSpace g
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨y, rfl⟩ := f.surjective x
  by_contra hy
  have hn : (f ⁻¹' U)ᶜ.Nonempty := ⟨y, hy⟩
  obtain ⟨z, hz, hclosed⟩ := nonempty_inter_closedPoints hn
    (ho.preimage f.continuous).isClosed_compl.isLocallyClosed
  apply hz
  let a := pointOfClosedPoint g z hclosed
  have ha : (a ≫ f) ≫ p = b := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (pointOfClosedPoint_comp g z hclosed =≫ b).trans (Category.id_comp _)
  exact h (a ≫ f) ha ⟨IdentityComponent.basePoint _,
    congrArg f (pointOfClosedPoint_apply g z hclosed _)⟩

/-- For an étale map injectivity on geometric points suffices, since its
open diagonal is then surjective. -/
private theorem openImmersion_of_injective {X Y : Over (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType X.hom] (j : X ⟶ Y) [Etale j.left]
    (h : Function.Injective (geometricMap k j)) : IsOpenImmersion j.left := by
  let f := pullback.fst j.left j.left
  let g := pullback.snd j.left j.left
  have hs : Surjective (pullback.diagonal j.left) := by
    refine ⟨Set.range_eq_univ.mp (open_eq_univ (f ≫ X.hom) _
      (IsOpenImmersion.isOpen_range _) ?_)⟩
    intro a ha
    have hb : (a ≫ g) ≫ X.hom = Spec.algebraMap k (AlgebraicClosure k) := by
      rw [Category.assoc, ← Over.w j, ← Category.assoc g, ← pullback.condition,
        Category.assoc, Over.w]
      exact ha
    let x : RingPoint k X (AlgebraicClosure k) :=
      Over.homMk (a ≫ f) ((Category.assoc _ _ _).trans ha)
    let y : RingPoint k X (AlgebraicClosure k) := Over.homMk (a ≫ g) hb
    have he : geometricMap k j x = geometricMap k j y := by
      apply Over.OverMorphism.ext
      change (a ≫ f) ≫ j.left = (a ≫ g) ≫ j.left
      rw [Category.assoc, Category.assoc, pullback.condition]
    have he' : a ≫ f = a ≫ g := congrArg CommaMorphism.left (h he)
    have hd : (a ≫ f) ≫ pullback.diagonal j.left = a := by
      apply pullback.hom_ext
      · simp [f]
      · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, he']
    rintro _ ⟨t, rfl⟩
    exact ⟨(a ≫ f) t, by rw [← Scheme.Hom.comp_apply, hd]⟩
  have : IsIso (pullback.diagonal j.left) :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, hs⟩
  have : Mono j.left := (pullback.isIso_diagonal_iff _).mp this
  exact IsOpenImmersion.of_flat_of_mono _

/-- Open subgroup immersions over a field are closed. -/
private theorem closedImmersion {P H : GroupScheme (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType H.X.hom] (j : P ⟶ H) [IsOpenImmersion j.hom.hom.left] :
    IsClosedImmersion j.hom.hom.left := by
  apply IsClosedImmersion.of_isPreimmersion
  apply isClosed_of_isOpen_of_mul_inv_mem H.X _ (IsOpenImmersion.isOpen_range _)
  intro K _ _ b x y hx hy
  let x' := FiniteEtaleImage.liftOver j.hom.hom x hx
  let y' := FiniteEtaleImage.liftOver j.hom.hom y hy
  have he : (x' * y'⁻¹) ≫ j.hom.hom = x * y⁻¹ := by
    rw [MonObj.mul_comp, GrpObj.inv_comp, FiniteEtaleImage.liftOver_fac,
      FiniteEtaleImage.liftOver_fac]
  rw [← he]
  rintro _ ⟨t, rfl⟩
  exact ⟨(x' * y'⁻¹).left t, rfl⟩

open ActionStabilizer in
private theorem regular_stabilizers (G : CommGroupScheme (Spec (CommRingCat.of k))) :
    HasQuasiCompactGeometricStabilizers k G (ModObj.regular G.X) := by
  let a : SchemeAction G.toGrp G.X := ModObj.regular G.X
  have h : stabGroup a = 1 := by
    apply mul_right_cancel (b := stabProj a)
    rw [one_mul]
    exact act_stabGroup_stabProj a
  let i := stabLift a 1 (𝟙 G.X) (a.act_one _)
  have : IsIso (stabProj a) := by
    refine ⟨i, stab_hom_ext a ?_ ?_, stabLift_stabProj _ _ _ _⟩
    · rw [Category.assoc, stabLift_stabGroup, MonObj.comp_one, Category.id_comp, h]
    · rw [Category.assoc, stabLift_stabProj, Category.comp_id, Category.id_comp]
  have : IsIso (stabProj a).left := inferInstanceAs (IsIso ((Over.forget _).map (stabProj a)))
  intro x
  change QuasiCompact (pullback.snd (stabProj a).left x.left)
  infer_instance

variable {G Q : CommGroupScheme (Spec (CommRingCat.of k))}

private theorem torsionFree_points (L : DiscreteSubgroup k G) : IsMulTorsionFree L.points := by
  let i := affinePointsTarget L.D L.incl (CommAlgCat.of k (AlgebraicClosure k))
  have := L.mono
  have := L.torsionFree
  have hi : Function.Injective i := fun _ _ h => (cancel_mono L.incl.hom.hom).mp h
  let e := (MonoidHom.ofInjective hi).symm
  exact Function.Injective.isMulTorsionFree e.toMonoidHom e.injective

private theorem frobenius_points [Finite k] (L : DiscreteSubgroup k G) :
    L.points.map (geometricFrobeniusOnPoints k G.toGrp).toMonoidHom = L.points := by
  let i := affinePointsTarget L.D L.incl (CommAlgCat.of k (AlgebraicClosure k))
  let σ := geometricFrobeniusOnPoints k G.toGrp
  let τ := geometricFrobeniusOnPoints k L.D
  have he (x) : σ (i x) = i (τ x) :=
    DFunLike.congr_fun (affinePointsTarget_naturality L.D L.incl
      (CommAlgCat.ofHom (FiniteField.geometricFrobenius k (AlgebraicClosure k)).toAlgHom)) x
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨τ x, (he x).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨i (τ.symm x), ⟨_, rfl⟩, (he _).trans (congrArg i (τ.apply_symm_apply _))⟩

variable [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType Q.X.hom]

omit [LocallyOfFiniteType Q.X.hom] in
private theorem quotient_properties [Finite k]
    (L : DiscreteSubgroup k G) (q : G.toGrp ⟶ Q.toGrp) (hq : IsGroupQuotient L q) :
    Etale q.hom.hom.left ∧ Surjective q.hom.hom.left ∧
    Function.Surjective (geometricHom k G Q q) ∧ (geometricHom k G Q q).ker = L.points := by
  obtain ⟨het, hs, hf, hpair⟩ := (latticeOrbit k G L G.X (ModObj.regular G.X)
    (regular_stabilizers G)).2 Q.X q.hom.hom hq
  refine ⟨het, hs, hf, ?_⟩
  let f := geometricHom k G Q q
  have hb (x : geometricPoints k G) : f 1 = f x ↔ ∃! d : L.points, d.val * 1 = x :=
    hpair (1 : geometricPoints k G) x
  ext x
  change f x = 1 ↔ x ∈ L.points
  rw [← map_one f, eq_comm, hb]
  simp only [mul_one]
  constructor
  · rintro ⟨d, rfl, -⟩
    exact d.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl, fun _ h => Subtype.ext h⟩

omit [LocallyOfFiniteType Q.X.hom] in
/-- On the neutral group, any point killed by the quotient belongs to a
torsion-free subgroup and has finite order. -/
private theorem neutral_injective (L : DiscreteSubgroup k G)
    (f : geometricPoints k G →* geometricPoints k Q) (hk : f.ker = L.points)
    (ht : ∀ x, componentProjection k G x = 1 → IsOfFinOrder x) :
    Function.Injective (f.comp (neutralInclusion k G)) := by
  have := torsionFree_points L
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro x hx
  have hxL : neutralInclusion k G x ∈ L.points := hk ▸ (show neutralInclusion k G x ∈ f.ker from hx)
  let d : L.points := ⟨neutralInclusion k G x, hxL⟩
  have hd : IsOfFinOrder d := by
    apply (L.points.subtype_injective.isOfFinOrder_iff).mp
    apply ht
    exact (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩
  have hi : Function.Injective (neutralInclusion k G) := by
    have : Mono (finiteTypeIdentityComponentι G.toGrp).hom.hom := Over.mono_of_mono_left _
    exact fun _ _ h => (cancel_mono (finiteTypeIdentityComponentι G.toGrp).hom.hom).mp h
  apply hi
  rw [map_one]
  exact congrArg Subtype.val hd.eq_one'

private theorem neutral_iso (L : DiscreteSubgroup k G) (q : G.toGrp ⟶ Q.toGrp)
    [Etale q.hom.hom.left] (hk : (geometricHom k G Q q).ker = L.points)
    (ht : ∀ x, componentProjection k G x = 1 → IsOfFinOrder x) :
    ∃ e : finiteTypeIdentityComponent G.toGrp ≅ finiteTypeIdentityComponent Q.toGrp,
      e.hom ≫ finiteTypeIdentityComponentι Q.toGrp = finiteTypeIdentityComponentι G.toGrp ≫ q := by
  let j := finiteTypeIdentityComponentι G.toGrp ≫ q
  have : Etale j.hom.hom.left := inferInstanceAs
    (Etale ((finiteTypeIdentityComponentι G.toGrp).hom.hom.left ≫ q.hom.hom.left))
  have : IsOpenImmersion j.hom.hom.left := by
    apply openImmersion_of_injective
    intro x y h
    apply neutral_injective L _ hk ht
    change (x ≫ (finiteTypeIdentityComponentι G.toGrp).hom.hom) ≫ q.hom.hom =
      (y ≫ (finiteTypeIdentityComponentι G.toGrp).hom.hom) ≫ q.hom.hom
    exact (Category.assoc x _ _).trans (h.trans (Category.assoc y _ _).symm)
  have := closedImmersion j
  exact ⟨IdentityComponent.FiniteType.isoOfIsOpenImmersion Q.toGrp j,
    IdentityComponent.FiniteType.isoOfIsOpenImmersion_hom_finiteTypeIdentityComponentι Q.toGrp j⟩

private theorem map_neutralRange (q : G.toGrp ⟶ Q.toGrp)
    (e : finiteTypeIdentityComponent G.toGrp ≅ finiteTypeIdentityComponent Q.toGrp)
    (he : e.hom ≫ finiteTypeIdentityComponentι Q.toGrp = finiteTypeIdentityComponentι G.toGrp ≫ q) :
    (neutralInclusion k G).range.map (geometricHom k G Q q) = (neutralInclusion k Q).range := by
  let s := affinePointsTarget _ e.hom (CommAlgCat.of k (AlgebraicClosure k))
  let t := affinePointsTarget _ e.inv (CommAlgCat.of k (AlgebraicClosure k))
  have h (x) : neutralInclusion k Q (s x) = geometricHom k G Q q (neutralInclusion k G x) := by
    change (x ≫ e.hom.hom.hom) ≫ (finiteTypeIdentityComponentι Q.toGrp).hom.hom =
      (x ≫ (finiteTypeIdentityComponentι G.toGrp).hom.hom) ≫ q.hom.hom
    rw [Category.assoc, Category.assoc]
    exact congrArg (fun m => x ≫ m.hom.hom) he
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨s x, h x⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨_, ⟨t y, rfl⟩, (h _).symm.trans ?_⟩
    apply congrArg (neutralInclusion k Q)
    change (y ≫ e.inv.hom.hom) ≫ e.hom.hom.hom = y
    rw [Category.assoc]
    exact (congrArg (fun m => y ≫ m.hom.hom) e.inv_hom_id).trans (Category.comp_id _)

private theorem components (L : DiscreteSubgroup k G)
    (f : geometricPoints k G →* geometricPoints k Q) (hf : Function.Surjective f)
    (hk : f.ker = L.points)
    (hm : (neutralInclusion k G).range.map f = (neutralInclusion k Q).range) :
    ∃ r : componentGroup k G →* componentGroup k Q,
      Function.Surjective r ∧ r.ker = L.points.map (componentProjection k G) ∧
      ∀ g, r (componentProjection k G g) = componentProjection k Q (f g) := by
  have h := Subgroup.map_le_iff_le_comap.mp hm.le
  refine ⟨QuotientGroup.map _ _ f h,
    QuotientGroup.map_surjective_of_surjective _ _ f ((QuotientGroup.mk'_surjective _).comp hf) h,
    ?_, fun _ => rfl⟩
  rw [QuotientGroup.ker_map, ← hm, Subgroup.comap_map_eq, Subgroup.map_sup,
    QuotientGroup.map_mk'_self, bot_sup_eq, hk]
  rfl

open IdentityComponent CategoryTheory.MonoidalCategory in
/-- Over an algebraically closed field, translate the compact neutral component
by a rational point in each of the finitely many components. -/
private theorem compact_of_finite_components [IsAlgClosed k]
    (H : GroupScheme (Spec (CommRingCat.of k))) [LocallyOfFiniteType H.X.hom]
    [Finite (_root_.ConnectedComponents H.X.left)] (hc : IsCompact (identitySet H)) :
    CompactSpace H.X.left := by
  choose x hx using pointComponent_surjective_of_isAlgClosed H
  let e (c) := SchemeAction.translationIso (ModObj.regular H.X) (x c)
  let V (c) := (e c).hom.left '' identitySet H
  have hV : (⋃ c, V c) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    let c := _root_.ConnectedComponents.mk y
    have hy : (e c).hom.left ((e c).inv.left y) = y := by
      change ((e c).inv ≫ (e c).hom).left y = y
      rw [Iso.inv_hom_id]
      rfl
    refine Set.mem_iUnion.mpr ⟨c, (e c).inv.left y, ?_, hy⟩
    apply _root_.ConnectedComponents.coe_eq_coe'.mp
    apply (translationComponents H (x c)).injective
    change _root_.ConnectedComponents.mk ((e c).hom.left ((e c).inv.left y)) =
      translationComponents H (x c) (pointComponent H 1)
    rw [hy, translationComponents_pointComponent, mul_one, hx]
  rw [← isCompact_univ_iff, ← hV]
  exact isCompact_iUnion fun c => hc.image (e c).hom.left.continuous

private theorem compact_pullback {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    (hc : QuasiCompact p) {K : Type u} [Field K] (φ : k →+* K) :
    CompactSpace (pullback p (Spec.map (CommRingCat.ofHom φ)) : Scheme.{u}) := by
  infer_instance

open IdentityComponent.FiniteType in
private theorem quasiCompact_of_finite (Q : CommGroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType Q.X.hom] (hc : QuasiCompact (finiteTypeIdentityComponent Q.toGrp).X.hom)
    (hfin : Finite (IdentityComponent.GeometricComponents k Q.toGrp)) : QuasiCompact Q.X.hom := by
  let φ := algebraMap k (AlgebraicClosure k)
  let B := GroupScheme.baseChange (specMap φ)
  let H := B.obj Q.toGrp
  let j := B.map (finiteTypeIdentityComponentι Q.toGrp)
  have : Finite (_root_.ConnectedComponents H.X.left) := hfin
  have : CompactSpace (B.obj (finiteTypeIdentityComponent Q.toGrp)).X.left :=
    compact_pullback _ hc φ
  have hcompact : CompactSpace H.X.left := by
    apply compact_of_finite_components H
    rw [← range_eq_identitySet H j]
    exact isCompact_range j.hom.hom.left.continuous
  have : CompactSpace (pullback Q.X.hom (specMap φ) : Scheme.{u}) := hcompact
  let p := pullback.fst Q.X.hom (specMap φ)
  have : CompactSpace Q.X.left := by
    rw [← isCompact_univ_iff, ← p.surjective.range_eq]
    exact isCompact_range p.continuous
  exact quasiCompact_of_compactSpace _

private theorem finite_iff_index (L : DiscreteSubgroup k G)
    (r : componentGroup k G →* componentGroup k Q) (hr : Function.Surjective r)
    (hk : r.ker = L.points.map (componentProjection k G)) :
    Finite (componentGroup k Q) ↔ (L.points.map (componentProjection k G)).FiniteIndex := by
  rw [← hk, Subgroup.finiteIndex_iff_finite_quotient]
  exact (Equiv.finite_iff (QuotientGroup.quotientKerEquivOfSurjective r hr).toEquiv).symm

open IdentityComponent in
private theorem quasiCompact_iff [Finite k]
    (hc : QuasiCompact (finiteTypeIdentityComponent Q.toGrp).X.hom)
    (L : DiscreteSubgroup k G) (r : componentGroup k G →* componentGroup k Q)
    (hr : Function.Surjective r) (hk : r.ker = L.points.map (componentProjection k G)) :
    QuasiCompact Q.X.hom ↔ IsComponentLattice (componentProjection k G)
      (geometricFrobeniusOnPoints k G.toGrp) L.points := by
  obtain ⟨_, hfin, e, _⟩ := pointComponents k Q
  constructor
  · exact fun h => ⟨torsionFree_points L, frobenius_points L,
      (finite_iff_index L r hr hk).mp (hfin h)⟩
  · intro h
    have := (finite_iff_index L r hr hk).mpr h.2.2
    exact quasiCompact_of_finite Q hc (Finite.of_surjective e e.surjective)

end LatticeGroup

open LatticeGroup in
/-- The group comparison for a discrete quotient, using the orbit, neutral
point and geometric component comparisons. -/
theorem latticeGroup : LatticeGroupStatement.{u} := by
  intro k _ _ G _ L Q _ q hq
  obtain ⟨het, hs, hf, hk⟩ := quotient_properties L q hq
  obtain ⟨e, he⟩ := neutral_iso L q hk (neutralPoint k G).2.2.1
  obtain ⟨r, hr, hker, hcomm⟩ := components L _ hf hk (map_neutralRange q e he)
  exact ⟨het, hs, hf, hk, ⟨e, he⟩, ⟨r, hr, hker, hcomm⟩,
    quasiCompact_iff (neutralPoint k Q).1 L r hr hker⟩

end Langlands.Ngo.Counting
