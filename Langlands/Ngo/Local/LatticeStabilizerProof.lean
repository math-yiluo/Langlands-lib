import Langlands.Ngo.Local.LatticeStabilizer
import Langlands.Ngo.Counting.GeometricStabilizerProof
import Langlands.AlgebraicGeometry.AlgebraicSpace.FieldSchemePoints

/-! # Geometric stabilizers with bounded component image -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Local

open Langlands.GroupScheme GaloisPoint GaloisPointComparison IdentityComponent
open Langlands.AlgebraicGeometry.PointTopology ActionStabilizer Langlands.Ngo.Counting

namespace LatticeStabilizer

/-- The stabilizer maps injectively modulo the lattice after passage to components. -/
private theorem finite_image {P B X : Type*} [CommGroup P] [CommGroup B] [MulAction P X]
    (c : P →* B) (hc : ∀ g, c g = 1 → IsOfFinOrder g)
    (L : Subgroup P) [IsMulTorsionFree L] [(L.map c).FiniteIndex]
    (x : X) (hf : ∀ d : L, d.val • x = x → d = 1) :
    Set.Finite (c '' {g : P | g • x = x}) := by
  apply Set.Finite.of_finite_image (f := QuotientGroup.mk' (L.map c)) (Set.toFinite _)
  rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩ he
  obtain ⟨l, hl, hel⟩ := (QuotientGroup.eq_iff_div_mem (N := L.map c)).mp he
  have hk : c ((g / h) / l) = 1 := by rw [map_div, map_div, div_eq_one, hel]
  obtain ⟨n, hn, heq⟩ := (hc _ hk).exists_pow_eq_one
  rw [div_pow, div_eq_one] at heq
  let d : L := ⟨l, hl⟩
  have hpow : (d ^ n : L).val • x = x := by
    change l ^ n • x = x
    rw [← heq]
    exact (MulAction.stabilizer P x).pow_mem ((MulAction.stabilizer P x).div_mem hg hh) n
  have hd : d = 1 :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hf _ hpow⟩).eq_one'
  have hl1 : l = 1 := congrArg Subtype.val hd
  exact div_eq_one.mp (hel.symm.trans (by rw [hl1, map_one]))

open CategoryTheory.MonoidalCategory in
/-- Each geometric component is covered by a translate of the identity component. -/
private theorem compact_component {K : Type u} [Field K] [IsAlgClosed K]
    (H : GroupScheme (Spec (CommRingCat.of K))) [LocallyOfFiniteType H.X.hom]
    (hc : IsCompact (identitySet H)) (c : _root_.ConnectedComponents H.X.left) :
    IsCompact {y : H.X.left | _root_.ConnectedComponents.mk y = c} := by
  obtain ⟨x, hx⟩ := pointComponent_surjective_of_isAlgClosed H c
  let e := SchemeAction.translationIso (ModObj.regular H.X) x
  apply (hc.image e.hom.left.continuous).of_isClosed_subset
  · obtain ⟨z, rfl⟩ := _root_.ConnectedComponents.surjective_coe c
    change IsClosed (_root_.ConnectedComponents.mk ⁻¹' {_root_.ConnectedComponents.mk z})
    rw [connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent
  intro y hy
  have h : e.hom.left (e.inv.left y) = y := by
    change (e.inv ≫ e.hom).left y = y
    rw [Iso.inv_hom_id]
    rfl
  refine ⟨e.inv.left y, ?_, h⟩
  apply _root_.ConnectedComponents.coe_eq_coe'.mp
  apply (translationComponents H x).injective
  change _root_.ConnectedComponents.mk (e.hom.left (e.inv.left y)) =
    translationComponents H x (pointComponent H 1)
  rw [h, translationComponents_pointComponent, mul_one, hx]
  exact hy

private theorem compact_of_components {K : Type u} [Field K] [IsAlgClosed K]
    (H : GroupScheme (Spec (CommRingCat.of K))) [LocallyOfFiniteType H.X.hom]
    (hc : IsCompact (identitySet H)) {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p]
    (i : Y ⟶ H.X.left) [IsClosedImmersion i]
    (s : Set (_root_.ConnectedComponents H.X.left)) (hs : s.Finite)
    (h : ∀ y : Y, IsClosed ({y} : Set Y) → _root_.ConnectedComponents.mk (i y) ∈ s) :
    CompactSpace Y := by
  let U (c) := {z : H.X.left | _root_.ConnectedComponents.mk z = c}
  have hU : IsCompact (⋃ c ∈ s, U c) :=
    hs.isCompact_biUnion fun c _ => compact_component H hc c
  have he : i ⁻¹' (⋃ c ∈ s, U c) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨z, hz, hy⟩ :=
      Langlands.AlgebraicGeometry.AlgebraicSpace.FieldSchemePoints.exists_closed_specialization p y
    refine Set.mem_iUnion₂.mpr ⟨_, h z hz, _root_.ConnectedComponents.coe_eq_coe'.mpr ?_⟩
    let : IsLocallyNoetherian H.X.left := LocallyOfFiniteType.isLocallyNoetherian H.X.hom
    exact (hy.map i.continuous).mem_open
      (Langlands.AlgebraicGeometry.locallyNoetherianConnectedComponentOpen_proof _ _)
      mem_connectedComponent
  rw [← isCompact_univ_iff, ← he]
  exact i.isClosedEmbedding.isCompact_preimage hU

private theorem fst_fibreHom {S Y : Scheme.{u}} {G : GroupScheme S} {Z : Over S}
    (a : SchemeAction G Z) (q : Y ⟶ Z.left) {b : Y ⟶ S} (h : q ≫ Z.hom = b) :
    (fibreHom a q h).hom.hom.left ≫ pullback.fst G.X.hom b =
      pullback.fst (stabProj a).left q ≫ (stabGroup a).left := by
  subst b
  rw [fibreHom_left, fibreIncl]
  exact pullback.lift_fst _ _ _

variable (k : Type u) [Field k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
  [LocallyOfFiniteType G.X.hom]

open IdentityComponent.FiniteType in
private theorem compact_identity [Finite k] :
    IsCompact (identitySet (baseChanged k (AlgebraicClosure k) G.toGrp)) := by
  have := (neutralPoint k G).1
  let B := GroupScheme.baseChange (IdentityComponent.FiniteType.specMap
    (algebraMap k (AlgebraicClosure k)))
  let j := B.map (finiteTypeIdentityComponentι G.toGrp)
  have hp : CompactSpace (pullback (finiteTypeIdentityComponent G.toGrp).X.hom
      (baseMap k (AlgebraicClosure k)) : Scheme.{u}) := by infer_instance
  have : CompactSpace (B.obj (finiteTypeIdentityComponent G.toGrp)).X.left := hp
  change IsCompact (identitySet (B.obj G.toGrp))
  rw [← IdentityComponent.FiniteType.range_eq_identitySet _ j]
  exact isCompact_range j.hom.hom.left.continuous

private theorem fibre_lft {S Y : Scheme.{u}} {H : GroupScheme S} {Z : Over S}
    [LocallyOfFiniteType H.X.hom] (a : SchemeAction H Z) (q : Y ⟶ Z.left) :
    LocallyOfFiniteType (pullback.snd (stabProj a).left q) :=
  MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
    (IsPullback.of_hasPullback (stabProj a).left q)
    (inferInstanceAs (LocallyOfFiniteType (stabProj a).left))

set_option maxHeartbeats 1000000 in
/-- A closed point of the geometric stabilizer fibre gives a geometric
point fixing `x`, in the same component of the geometric group. -/
private theorem fibre_component {X : Over (Spec (CommRingCat.of k))}
    (a : SchemeAction G.toGrp X) (x : RingPoint k X (AlgebraicClosure k))
    (y : (pullback (stabProj a).left x.left : Scheme)) (hy : IsClosed ({y} : Set _)) :
    letI := geometricAction k G a
    _root_.ConnectedComponents.mk ((fibreHom a x.left (Over.w x)).hom.hom.left y) ∈
      geometricPointComponent k G '' {g : geometricPoints k G | g • x = x} := by
  let := geometricAction k G a
  have : LocallyOfFiniteType G.toGrp.X.hom := ‹LocallyOfFiniteType G.X.hom›
  let p : pullback (stabProj a).left x.left ⟶ Spec (CommRingCat.of (AlgebraicClosure k)) :=
    pullback.snd (stabProj a).left x.left
  have : LocallyOfFiniteType p := fibre_lft a x.left
  let r := pullback.fst (stabProj a).left x.left
  let i := (fibreHom a x.left (Over.w x)).hom.hom
  let u := pointOfClosedPoint p y hy
  have hu : u ≫ p = 𝟙 _ := pointOfClosedPoint_comp p y hy
  have hux : (u ≫ r) ≫ (stabProj a).left = x.left := by
    erw [Category.assoc, pullback.condition, ← Category.assoc, hu]
    exact Category.id_comp x.left
  let t : ringTest k (AlgebraicClosure k) ⟶ stab a := Over.homMk (u ≫ r) (by
    erw [← Over.w (stabProj a), ← Category.assoc, hux, Over.w x])
  have htx : t ≫ stabProj a = x := Over.OverMorphism.ext hux
  let z : rationalPoints (baseChanged k (AlgebraicClosure k) G.toGrp) :=
    Over.homMk (u ≫ i.left) (by
      change (u ≫ i.left) ≫ _ = 𝟙 _
      erw [Category.assoc, Over.w i]
      exact hu)
  let e := baseChangeCoeffEquiv k (AlgebraicClosure k) G.toGrp
  have he : e z = t ≫ stabGroup a := by
    apply Over.OverMorphism.ext
    rw [baseChangeCoeffEquiv_left]
    change (u ≫ i.left) ≫ _ = (u ≫ r) ≫ (stabGroup a).left
    erw [Category.assoc, fst_fibreHom a x.left (Over.w x), Category.assoc]
  refine ⟨e z, ?_, ?_⟩
  · change a.act (e z) x = x
    erw [he, ← htx, ← a.naturality, act_stabGroup_stabProj]
    rfl
  · change pointComponent _ (e.symm (e z)) = _
    rw [e.symm_apply_apply]
    exact congrArg (fun w => _root_.ConnectedComponents.mk (i.left w))
      (pointOfClosedPoint_apply p y hy (basePoint _))

private theorem qc_of_finite [Finite k] {X : Over (Spec (CommRingCat.of k))}
    (a : SchemeAction G.toGrp X) (x : RingPoint k X (AlgebraicClosure k))
    (hf : letI := geometricAction k G a
          Set.Finite (componentProjection k G '' {g : geometricPoints k G | g • x = x})) :
    QuasiCompact (pullback.snd (stabProj a).left x.left) := by
  let := geometricAction k G a
  obtain ⟨e, _, he, _, _⟩ := (pointComponents k G).2.2
  have hs : Set.Finite (geometricPointComponent k G '' {g : geometricPoints k G | g • x = x}) := by
    simpa only [Set.image_image, he] using hf.image e
  let i : pullback (stabProj a).left x.left ⟶
      (baseChanged k (AlgebraicClosure k) G.toGrp).X.left :=
    (fibreHom a x.left (Over.w x)).hom.hom.left
  have : LocallyOfFiniteType G.toGrp.X.hom := ‹LocallyOfFiniteType G.X.hom›
  have : Subsingleton (ringTest k (AlgebraicClosure k)).left := by
    change Subsingleton (Spec (CommRingCat.of (AlgebraicClosure k)) : Scheme)
    infer_instance
  have : IsClosedImmersion i := isClosedSubgroup_fibreHom a x.left (Over.w x)
  let p : pullback (stabProj a).left x.left ⟶ Spec (CommRingCat.of (AlgebraicClosure k)) :=
    pullback.snd (stabProj a).left x.left
  have : LocallyOfFiniteType p := fibre_lft a x.left
  have := compact_of_components _ (compact_identity k G) p
    i _ hs (fibre_component k G a x)
  exact quasiCompact_of_compactSpace p

end LatticeStabilizer

open LatticeStabilizer in
theorem latticeStabilizer : LatticeStabilizerStatement.{u} := by
  intro k _ _ G _ X a
  let := geometricAction k G a
  refine ⟨⟨fun h x => (geometricStabilizer k G X a h x).1,
    fun h x => qc_of_finite k G a x (h x)⟩, ?_⟩
  intro L hL hi
  refine ⟨fun h x => (geometricStabilizer k G X a h x).2.2 L hL, ?_⟩
  intro hf x
  exact qc_of_finite k G a x
    (finite_image (componentProjection k G) (neutralPoint k G).2.2.1 L x (hf x))

end Langlands.Ngo.Local
