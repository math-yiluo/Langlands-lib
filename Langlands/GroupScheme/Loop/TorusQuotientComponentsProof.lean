import Langlands.GroupScheme.Loop.TorusQuotientComponents
import Langlands.GroupScheme.Loop.NeutralComponentsProof
import Langlands.GroupScheme.Loop.HomogeneousImmersion
import Langlands.GroupScheme.Loop.SmoothAffineGrassmannianFiniteTypeProof
import Langlands.GroupScheme.Torus.RelativeHenselianSplitting
import Langlands.GroupScheme.Torus.RelativeGeometry
import Langlands.GroupScheme.Torus.UniversalPoint
import Langlands.AlgebraicGeometry.IndSchemeClosedEmbeddingProof
import Langlands.AlgebraicGeometry.IndSchemePresentation.FixedFieldPoints
import Langlands.AlgebraicGeometry.IndSchemeTopologyProof

/-! # A torus quotient gives an injection on geometric Picard components -/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.GroupScheme.Loop

open FppfTorsor IndSchemePresentation HomogeneousQuotientFromEmbedding Langlands.Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem injective_components {X : Type u} {Y : Type v}
    [Group X] [TopologicalSpace X] [SeparatelyContinuousMul X]
    [Group Y] [TopologicalSpace Y] [SeparatelyContinuousMul Y]
    (f : X →* Y) (hf : _root_.Topology.IsClosedEmbedding f) (ho : IsOpen (Set.range f)) :
    Function.Injective (componentMap f hf.continuous) := by
  have hcl : IsClopen (Set.range f) := ⟨hf.isClosed_range, ho⟩
  have hsub := hcl.connectedComponent_subset (show (1 : Y) ∈ Set.range f from ⟨1, map_one f⟩)
  have hc : IsPreconnected (f ⁻¹' connectedComponent (1 : Y)) := by
    apply hf.isInducing.isPreconnected_image.mp
    rw [Set.image_preimage_eq_of_subset hsub]
    exact isPreconnected_connectedComponent
  apply (injective_iff_map_eq_one _).mpr
  intro z hz
  obtain ⟨x, rfl⟩ := (componentGroup_spec.{u, u} X).1 z
  change componentProjection Y (f x) = 1 at hz
  have hx : f x ∈ connectedComponent (1 : Y) := by
    rw [← (componentGroup_spec.{v, v} Y).2.1]
    exact hz
  have h1 : (1 : X) ∈ f ⁻¹' connectedComponent (1 : Y) := by
    rw [Set.mem_preimage, map_one]
    exact mem_connectedComponent
  change x ∈ ((componentProjection X).ker : Set X)
  rw [(componentGroup_spec.{u, u} X).2.1]
  exact hc.subset_connectedComponent h1 hx

variable {K : Type u} [Field K]
local notation "k₀" => CommRingCat.of K
local notation "R₀" => CommRingCat.of (PowerSeries K)
local notation "A₀" => CommAlgCat.of (CommRingCat.of K) K

private theorem unit_ratio {L : Type u} [Field L] [Algebra K L] (σ : L →ₐ[K] L)
    (x : (LaurentSeries L)ˣ) :
    let A := CommAlgCat.of k₀ L
    let f : A ⟶ A := CommAlgCat.ofHom (R := k₀) σ
    ∃ y : (PowerSeries L)ˣ, Units.map ((restrict k₀).app A).hom.toMonoidHom y =
      x⁻¹ * Units.map (puncturedMap (k := k₀) f).toMonoidHom x := by
  let A := CommAlgCat.of k₀ L
  let f : A ⟶ A := CommAlgCat.ofHom (R := k₀) σ
  let t : LaurentSeries L := x.val
  have ht : IsUnit t.powerSeriesPart := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero]
    exact isUnit_iff_ne_zero.mpr (HahnSeries.coeff_order_eq_zero.not.mpr x.ne_zero)
  let u := ht.unit
  let m : LaurentSeries L := HahnSeries.single t.order 1
  have hm : laurentMap (k := k₀) f m = m := by
    ext n
    rw [laurentMap_coeff]
    simp only [m, HahnSeries.coeff_single]
    split <;> simp
  have he : m * (u.val : LaurentSeries L) = x.val :=
    LaurentSeries.single_order_mul_powerSeriesPart t
  refine ⟨u⁻¹ * Units.map (discMap (k := k₀) f).toMonoidHom u, ?_⟩
  apply (eq_inv_mul_iff_mul_eq).mpr
  apply Units.ext
  change x.val * ((↑(↑(u⁻¹) * discMap (k := k₀) f u.val : PowerSeries L)) : LaurentSeries L) =
    laurentMap (k := k₀) f x.val
  rw [← he, map_mul (laurentMap (k := k₀) f), hm, laurentMap_coe, mul_assoc]
  congr 1
  rw [← map_mul, ← mul_assoc, Units.mul_inv, one_mul]

variable {H G C : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}

private def torusCoords {I : Type u} [Finite I] (e : C ≅ splitTorus (Spec R₀) I)
    (A : CommAlgCat.{u} R₀) : C.affinePoints A ≃* (I → Aˣ) :=
  (isoPointsEquiv e ((algSpec R₀).obj (op A))).trans
    (splitTorus.algebraPointsEquiv (R := R₀) I A)

private theorem torusCoords_map {I : Type u} [Finite I] (e : C ≅ splitTorus (Spec R₀) I)
    {A B : CommAlgCat.{u} R₀} (f : A ⟶ B) (x : C.affinePoints A) :
    torusCoords e B (C.affinePointMap f x) =
      fun i => Units.map f.hom.toMonoidHom (torusCoords e A x i) := by
  unfold torusCoords
  simp only [MulEquiv.trans_apply, isoPointsEquiv_apply, affinePointMap_apply, Category.assoc]
  exact splitTorus.algebraPointsEquiv_naturality (R := R₀) I f.hom (x ≫ e.hom.hom.hom)

private theorem torus_fixed [Smooth C.X.hom] [IsAffineHom C.X.hom] (h : IsSplitTorus C) :
    FixedOnClosedFields (grassmannian (k := k₀) C) := by
  obtain ⟨I, _, ⟨e⟩⟩ := h
  intro L _ _ _ σ x
  obtain ⟨c, rfl⟩ := (fieldCosetComparison (k := k₀) C L (Or.inl inferInstance)).2 x
  let A := CommAlgCat.of k₀ L
  let f : A ⟶ A := CommAlgCat.ofHom (R := k₀) σ
  refine (ofCoset_natural (k := k₀) C f c).trans (congrArg _ ?_)
  symm
  induction c using Quotient.inductionOn with
  | _ g =>
    apply Quotient.sound
    change QuotientGroup.leftRel (integral (k := k₀) C A) g ((loop (k := k₀) C).map f g)
    rw [QuotientGroup.leftRel_apply]
    let D := (disc k₀).obj A
    let B := (punctured k₀).obj A
    let z : C.affinePoints B := g
    choose y hy using fun i => unit_ratio σ (torusCoords e B z i)
    refine ⟨(torusCoords e D).symm y, ?_⟩
    apply (torusCoords e B).injective
    change torusCoords e B (C.affinePointMap ((restrict k₀).app A) _) =
      torusCoords e B (z⁻¹ * C.affinePointMap ((punctured k₀).map f) z)
    rw [torusCoords_map, MulEquiv.apply_symm_apply, map_mul, map_inv, torusCoords_map]
    exact funext hy

private theorem torus_discrete [IsAlgClosed K] [Smooth C.X.hom] [IsAffineHom C.X.hom]
    (h : IsSplitTorus C) (P : IndSchemePresentation (grassmannian (k := k₀) C))
    (hp : P.FiniteType) : @DiscreteTopology _ P.geometricTopology :=
  ((geometricTopology_spec P).2 hp
    (((torus_fixed h).constantOnDomains P).finite_stagePoints P hp)).1

private theorem henselian_disc : HenselianLocalRing (PowerSeries K) := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries K)) (PowerSeries K) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  constructor
  intro f hf x hx hu
  exact HenselianRing.is_henselian f hf x hx (hu.map _)

private theorem lift_sections [IsAlgClosed K] (p : G ⟶ C) [Smooth p.hom.hom.left]
    [Surjective p.hom.hom.left] : Function.Surjective (rationalPoints.map p) := by
  intro z
  have : HenselianLocalRing (PowerSeries K) := henselian_disc
  let : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
  let a : Spec R₀ ⟶ C.X.left := z.left
  let b := p.hom.hom.left
  let U := Over.mk (pullback.fst a b)
  have : Smooth U.hom := inferInstanceAs (Smooth (pullback.fst a b))
  have hs : Surjective U.hom := inferInstanceAs (Surjective (pullback.fst a b))
  obtain ⟨y, hy⟩ := hs.surj (Spec.algebraMap (PowerSeries K) K (IsLocalRing.closedPoint K))
  obtain ⟨w⟩ := nonempty_ringPoint_of_isAlgClosed (PowerSeries K) U K y hy
  obtain ⟨s, hs, -⟩ :=
    Langlands.CommutativeAlgebra.HenselianSections.exists_section_of_smooth_of_surjective
      (R := PowerSeries K) (K := K) PowerSeries.constantCoeff_surj U.hom w.left (Over.w w)
  let t := s ≫ pullback.snd a b
  have ht : t ≫ b = a := by
    change s ≫ pullback.fst a b = 𝟙 _ at hs
    unfold t
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hs, Category.id_comp]
  refine ⟨Over.homMk t ?_, Over.OverMorphism.ext ht⟩
  rw [← Over.w p.hom.hom, ← Category.assoc, ht]
  exact Over.w z

private def torus_quotient [Smooth C.X.hom] [IsAffineHom C.X.hom] [IsAffineHom G.X.hom]
    (i : H ⟶ G) (p : G ⟶ C) [Smooth p.hom.hom.left] [Surjective p.hom.hom.left]
    (he : ∀ (T : Over (Spec R₀)) (g : T ⟶ G.X),
      g ≫ p.hom.hom = 1 ↔ g ∈ (SubgroupFunctor.range i).carrier T) :
    HomogeneousQuotient i where
  scheme := C.X
  projection := p.hom.hom
  separated := inferInstance
  locallyOfFiniteType := inferInstance
  quasiCompact := inferInstance
  smooth_projection := inferInstance
  surjective_projection := inferInstance
  quasiCompact_projection := by
    have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    have : IsAffine C.X.left := isAffine_of_isAffineHom C.X.hom
    have : IsAffineHom p.hom.hom.left := isAffineHom_of_isAffine _
    infer_instance
  fibers T g h := by
    rw [← he, MonObj.mul_comp, GrpObj.inv_comp, inv_mul_eq_one]

section ChangeGroup

variable [IsAlgClosed K] [IsCommMonObj H.X] [IsCommMonObj G.X] [IsCommMonObj C.X]
  [Smooth H.X.hom] [Smooth G.X.hom] [Smooth C.X.hom]
  [IsAffineHom H.X.hom] [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  (ht : TwistedTorsorStatement.{u})

omit [IsAlgClosed K] in
private theorem change_loop (i : H ⟶ G) (x : (loop (k := k₀) H).obj A₀) :
    (mapGroupOfTwists ht i).app A₀ (picardLoop ht H A₀ x) =
      picardLoop ht G A₀ (targetLoop i x) :=
  extendClass_ofLoop ht i (A := A₀) x

private def change_group (i : H ⟶ G) :
    (Picard.functorOfTwists ht H).obj A₀ →* (Picard.functorOfTwists ht G).obj A₀ where
  toFun := (mapGroupOfTwists ht i).app A₀
  map_one' := by simpa only [map_one] using change_loop ht i 1
  map_mul' x y := by
    obtain ⟨s, rfl⟩ := picardLoop_surjective H ht x
    obtain ⟨t, rfl⟩ := picardLoop_surjective H ht y
    rw [← map_mul, change_loop, change_loop, change_loop, map_mul, map_mul]

private theorem exact_picard (i : H ⟶ G) (p : G ⟶ C)
    [Smooth p.hom.hom.left] [Surjective p.hom.hom.left]
    (he : ∀ (T : Over (Spec R₀)) (g : T ⟶ G.X),
      g ≫ p.hom.hom = 1 ↔ g ∈ (SubgroupFunctor.range i).carrier T) :
    Set.range (change_group ht i) = (change_group ht p) ⁻¹' {1} := by
  have hl (x : (loop (k := k₀) G).obj A₀) :
      targetLoop p x = 1 ↔ ∃ y, targetLoop i y = x :=
    he (puncturedSpec A₀) x
  have hi (x) : change_group ht i (picardLoop ht H A₀ x) =
      picardLoop ht G A₀ (targetLoop i x) := change_loop ht i x
  have hp (x) : change_group ht p (picardLoop ht G A₀ x) =
      picardLoop ht C A₀ (targetLoop p x) := change_loop ht p x
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨x, rfl⟩ := picardLoop_surjective H ht w
    change change_group ht p (change_group ht i _) = 1
    rw [hi, hp, (hl _).mpr ⟨x, rfl⟩, map_one]
  · obtain ⟨x, rfl⟩ := picardLoop_surjective G ht z
    intro hx
    change change_group ht p (picardLoop ht G A₀ x) = 1 at hx
    rw [hp] at hx
    have hm : targetLoop p x ∈ (sectionLoop C).range := by
      rw [← picardLoop_ker C ht]
      exact hx
    obtain ⟨s, hs⟩ := hm
    obtain ⟨t, rfl⟩ := lift_sections p s
    have ht' : picardLoop ht G A₀ (sectionLoop G t) = 1 := by
      change sectionLoop G t ∈ (picardLoop ht G A₀).ker
      rw [picardLoop_ker]
      exact ⟨t, rfl⟩
    obtain ⟨y, hy⟩ := (hl (x * (sectionLoop G t)⁻¹)).mp (by
      rw [map_mul, map_inv, targetLoop_sectionLoop, hs, mul_inv_cancel])
    refine ⟨picardLoop ht H A₀ y, ?_⟩
    rw [hi, hy, map_mul, map_inv, ht', inv_one, mul_one]

end ChangeGroup

private theorem range_components {X Y Z : Type*}
    [Group X] [TopologicalSpace X] [SeparatelyContinuousMul X]
    [Group Y] [TopologicalSpace Y] [SeparatelyContinuousMul Y]
    [Group Z] [TopologicalSpace Z] [SeparatelyContinuousMul Z]
    (f : X →* Y) (b : Z →* X) (hf : Continuous f) (hb : Continuous b)
    (hs : Function.Surjective (componentMap b hb)) :
    (componentMap f hf).range = (componentMap (f.comp b) (hf.comp hb)).range := by
  have e (z : ComponentGroup Z) : componentMap f hf (componentMap b hb z) =
      componentMap (f.comp b) (hf.comp hb) z := by
    obtain ⟨w, rfl⟩ := (componentGroup_spec.{_, 0} Z).1 z
    rfl
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := hs x
    exact ⟨z, (e z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, e z⟩

/-- The geometric injection and the description of its image from the neutral model. -/
theorem torusQuotientComponents : TorusQuotientComponentsStatement.{u} := by
  intro K _ _ ht H G C _ _ _ _ _ _ _ i _ p hC hp hs he P Q
  let A := CommAlgCat.of (CommRingCat.of K) K
  let X := (Picard.functorOfTwists ht H).obj A
  let Y := (Picard.functorOfTwists ht G).obj A
  let : TopologicalSpace X := P.geometricTopology
  let : TopologicalSpace Y := Q.geometricTopology
  have : HenselianLocalRing (PowerSeries K) := henselian_disc
  let : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
  have hsplit : IsSplitTorus C :=
    RelativeTorus.IsTorus.isSplitTorus_of_henselian (R := PowerSeries K) (k := K)
      PowerSeries.constantCoeff_surj hC
  have : IsAffineHom C.X.hom := hsplit.isAffineHom
  have : Smooth C.X.hom := hC.smooth
  let D := torus_quotient i p he
  have : IsAffine D.scheme.left := isAffine_of_isAffineHom C.X.hom
  let f : X →* Y := change_group ht i
  have hf : _root_.Topology.IsClosedEmbedding f :=
    geometricClosedEmbedding _ (mapGroupOfTwists_isClosedImmersionOnAffines_of_affine ht D) P Q
  have ho : IsOpen (Set.range f) := by
    obtain ⟨T, hT⟩ := smoothAffineGrassmannianFiniteType K C inferInstance inferInstance
    let W := (Picard.functorOfTwists ht C).obj A
    let : TopologicalSpace W := T.geometricTopology
    have : DiscreteTopology W := torus_discrete hsplit T hT
    have hcont : Continuous (change_group ht p) :=
      (geometricContinuity Q).1 T (mapGroupOfTwists ht p)
    rw [show Set.range f = _ from exact_picard ht i p he]
    exact (isOpen_discrete ({1} : Set W)).preimage hcont
  refine ⟨f, fun _ => rfl, ho, hf, ?_⟩
  intro _ _
  refine ⟨injective_components f hf ho, ?_⟩
  intro N _ _ _ j hj hc R hR
  let Z := (Picard.functorOfTwists ht N).obj A
  let : TopologicalSpace Z := R.geometricTopology
  obtain ⟨_, _, _, _, b, _, eb, _, _, hb, ex⟩ :=
    neutralComponents.2 ht H N j hj hc R P hR
  refine ⟨f.comp b, ?_, hf.continuous.comp hb.continuous, ?_⟩
  · intro z
    rw [MonoidHom.comp_apply, eb, mapGroupOfTwists_comp]
    rfl
  · intro _
    exact range_components f b hf.continuous hb.continuous ex.1

end Langlands.GroupScheme.Loop
