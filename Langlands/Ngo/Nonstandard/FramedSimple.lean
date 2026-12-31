import Langlands.Ngo.Nonstandard.SimpleArc
import Langlands.Ngo.Hitchin.LineFrameDegree
import Langlands.Ngo.Hitchin.LinearFlatJetEvaluation
import Langlands.Ngo.Hitchin.LineTwistOpen

/-! # The open simple locus of a section in line frames -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open AlgebraicGeometry CategoryTheory PowerSeries
open Langlands.AlgebraicGeometry.Picard
open CommRingCat (ofHom)

namespace Langlands.Ngo.Nonstandard.FramedSimple
open Hitchin Hitchin.JetFlat IsLocalRing

variable {A R S Ω : Type u} [CommRing A] [CommRing R] [CommRing S] [Field Ω]
    {Y : Scheme.{u}} {Z : Over Y} {D : LineBundle Y} {n : ℕ}
    (F : LineFrameSection D Z n) (π : Z.left ⟶ sp A)

abbrev chart (i : sp R ⟶ Z.left) : Over.mk (i ≫ Z.hom) ⟶ Z := Over.homMk i rfl

def equation (i : sp R ⟶ Z.left) (r : LineFrame D (Over.mk (i ≫ Z.hom))) : R :=
  (Scheme.ΓSpecIso (.of R)).hom (F.value (chart i) r)

abbrev restrict (i : sp R ⟶ Z.left) (g : R →+* S) :
    Over.mk ((sm g ≫ i) ≫ Z.hom) ⟶ Over.mk (i ≫ Z.hom) :=
  Over.homMk (sm g) (Category.assoc _ _ _).symm

theorem equation_map (i : sp R ⟶ Z.left) (r : LineFrame D (Over.mk (i ≫ Z.hom))) (g : R →+* S) :
    equation F (sm g ≫ i) (r.restrict (restrict i g)) = g (equation F i r) := by
  unfold equation
  have he : chart (sm g ≫ i) = restrict i g ≫ chart i := by ext1; rfl
  rw [he, ← F.natural]
  let z := (Scheme.ΓSpecIso (.of R)).hom (F.value (chart i) r)
  have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (ofHom g)) z
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of S)).inv).injective
  rw [Iso.hom_inv_id_apply]
  change _ = (Scheme.ΓSpecIso (.of S)).inv (g z)
  change (Scheme.ΓSpecIso (.of S)).inv (g z) = (sm g).appTop ((Scheme.ΓSpecIso (.of R)).inv z) at h
  rw [h]
  unfold z
  rw [Iso.hom_inv_id_apply]
  rfl

theorem order_eq (i : sp (PowerSeries Ω) ⟶ Z.left)
    (r s : LineFrame D (Over.mk (i ≫ Z.hom))) :
    (equation F i r).order = (equation F i s).order := by
  unfold equation
  have hu : IsUnit ((Scheme.ΓSpecIso (.of (PowerSeries Ω))).hom ((s.ratio r).val ^ n)) :=
    ((s.ratio r).isUnit.pow n).map (Scheme.ΓSpecIso (.of (PowerSeries Ω))).hom.hom
  rw [F.change (chart i) s r, map_mul, order_mul, order_zero_of_isUnit hu, zero_add]

/-- An arc stays over a constant parameter and has a nonzero discriminant
coefficient in degree zero or one when the section is the discriminant. -/
def HasArc (x : sp Ω ⟶ Z.left) : Prop :=
  ∃ (j : sp (PowerSeries Ω) ⟶ Z.left) (r : LineFrame D (Over.mk (j ≫ Z.hom))),
    sm constantCoeff ≫ j = x ∧ j ≫ π = sm C ≫ x ≫ π ∧ (equation F j r).order < 2

private theorem sm_inj {g h : R →+* S} (he : sm g = sm h) : g = h :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective he)

private theorem lift_local {B : Type u} [CommRing B] [IsLocalRing B]
    {V W : Scheme.{u}} (i : V ⟶ W) [IsOpenImmersion i] (x : sp B ⟶ W)
    (hx : x (closedPoint B) ∈ Set.range i) : ∃ y, y ≫ i = x := by
  have h : Set.range x ⊆ Set.range i := by
    rintro _ ⟨z, rfl⟩
    exact ((specializes_closedPoint z).map x.continuous).mem_open i.isOpenMap.isOpen_range hx
  exact ⟨_, IsOpenImmersion.lift_fac i x h⟩

theorem chart_iff [Smooth π] (i : sp R ⟶ Z.left) [IsOpenImmersion i]
    (r : LineFrame D (Over.mk (i ≫ Z.hom))) (b : R →+* Ω) :
    sm b (closedPoint Ω) ∈ SimpleArc.locus (Spec.preimage (i ≫ π)).hom (equation F i r) ↔
      HasArc F π (sm b ≫ i) := by
  let f := (Spec.preimage (i ≫ π)).hom
  have he : i ≫ π = sm f := (Spec.map_preimage _).symm
  have hf : f.Smooth := by
    have h : Smooth (sm f) := he ▸ (inferInstanceAs (Smooth (i ≫ π)))
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mp h
  have hb : sm b (closedPoint Ω) = (⟨RingHom.ker b, RingHom.ker_isPrime b⟩ : PrimeSpectrum R) := by
    apply PrimeSpectrum.ext
    change Ideal.comap b (closedPoint Ω).asIdeal = RingHom.ker b
    rw [Ideal.eq_bot_of_prime (closedPoint Ω).asIdeal]
    rfl
  rw [hb, SimpleArc.mem_locus f hf]
  constructor
  · rintro ⟨g, hx, hp, ha⟩
    refine ⟨sm g ≫ i, r.restrict (restrict i g), ?_, ?_, ?_⟩
    · rw [← Category.assoc, sm_comp, hx]
    · rw [Category.assoc, Category.assoc, he, sm_comp, sm_comp, sm_comp, hp]
    · rwa [equation_map]
  · rintro ⟨j, s, hx, hp, ha⟩
    have hr : j (closedPoint (PowerSeries Ω)) ∈ Set.range i := by
      have : IsLocalHom (ofHom (constantCoeff (R := Ω))).hom :=
        ⟨fun _ h => isUnit_iff_constantCoeff.mpr h⟩
      refine ⟨sm b (closedPoint Ω), ?_⟩
      change (sm b ≫ i) (closedPoint Ω) = _
      rw [← hx, Scheme.Hom.comp_apply, sm, Spec_closedPoint]
    obtain ⟨y, hy⟩ := lift_local i j hr
    obtain ⟨g, rfl⟩ := Spec.map_surjective y
    subst j
    let u := g.hom
    refine ⟨u, sm_inj ?_, sm_inj ?_, ?_⟩
    · rw [← sm_comp, ← cancel_mono i, Category.assoc]
      exact hx
    · rw [← sm_comp, ← sm_comp, ← sm_comp, ← he, ← Category.assoc, ← Category.assoc (sm b)]
      exact hp
    · rw [← equation_map F i r u, order_eq F (sm u ≫ i) (r.restrict (restrict i u)) s]
      exact ha

/-- Union of the simple loci on all affine open charts carrying frames. -/
def locus : Z.left.Opens where
  carrier := {x | ∃ (R : Type u) (_ : CommRing R) (i : sp R ⟶ Z.left) (_ : IsOpenImmersion i)
    (r : LineFrame D (Over.mk (i ≫ Z.hom))),
    x ∈ i '' (SimpleArc.locus (Spec.preimage (i ≫ π)).hom (equation F i r) : Set (PrimeSpectrum R))}
  is_open' := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨R, _, i, hi, r, hx⟩
    exact ⟨_, fun _ hy => ⟨R, inferInstance, i, hi, r, hy⟩,
      i.isOpenMap _ (SimpleArc.locus _ _).isOpen, hx⟩

private theorem affine_frame (z : Z.left) :
    ∃ (R : Type u) (_ : CommRing R) (i : sp R ⟶ Z.left) (_ : IsOpenImmersion i),
      Nonempty (LineFrame D (Over.mk (i ≫ Z.hom))) ∧ z ∈ Set.range i := by
  obtain ⟨V, t, ht, ⟨e⟩, v, rfl⟩ := exists_framed_neighborhood D Z z
  let c := V.left.affineCover.f (V.left.affineCover.idx v)
  let g : Over.mk ((c ≫ t.left) ≫ Z.hom) ⟶ V := Over.homMk c (by rw [Category.assoc, Over.w]; rfl)
  obtain ⟨w, hw⟩ := V.left.affineCover.covers v
  refine ⟨V.left.affineOpenCover.X (V.left.affineCover.idx v), inferInstance, c ≫ t.left,
    inferInstance, ⟨e.restrict g⟩, w, ?_⟩
  exact congrArg t.left hw

/-- Membership is intrinsic and is tested by a single arc through the point. -/
theorem mem_locus [Smooth π] (x : sp Ω ⟶ Z.left) :
    x (closedPoint Ω) ∈ locus F π ↔ HasArc F π x := by
  constructor
  · rintro ⟨R, _, i, hi, r, z, hz, he⟩
    obtain ⟨y, rfl⟩ := lift_local i x ⟨z, he⟩
    obtain ⟨b, rfl⟩ := Spec.map_surjective y
    apply (chart_iff F π i r b.hom).mp
    have hy : z = sm b.hom (closedPoint Ω) := i.isOpenEmbedding.injective he
    rwa [← hy]
  · intro hx
    obtain ⟨R, _, i, hi, ⟨r⟩, h⟩ := affine_frame (D := D) (Z := Z) (x (closedPoint Ω))
    obtain ⟨y, rfl⟩ := lift_local i x h
    obtain ⟨b, rfl⟩ := Spec.map_surjective y
    exact ⟨R, inferInstance, i, hi, r, _, (chart_iff F π i r b.hom).mpr hx, rfl⟩

end Langlands.Ngo.Nonstandard.FramedSimple
