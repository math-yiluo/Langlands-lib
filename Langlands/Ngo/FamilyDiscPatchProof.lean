import Langlands.Ngo.FamilyDiscPatch
import WeilConjectures.AlgebraicGeometry.Curve.ClosedPoint
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.RingTheory.Unramified.Field

/-!
# The Cartier diagram for a family of marked curves

The key local calculation is `marked_disc`. The closed immersion of the second
truncation forces the marked ideal to cut out exactly the zero section.
`disc_comap` transports this calculation to arbitrary coefficient algebras.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Scheme.IdealSheafData
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Ngo.FamilyDisc
open GroupScheme GroupScheme.Loop Hitchin

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (s : Finset X.left)
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))

private abbrev marked := vanishingIdeal (marks X s hs)

private lemma marks_support : ((marked X s hs).support : Set X.left) = s :=
  coe_support_vanishingIdeal _

include hs in
open scoped Classical in
private lemma cut (x : X.left) : IsClosed ((s : Set X.left) \ {x}) := by
  have e : (s : Set X.left) \ {x} = ⋃ y : s, if y.val = x then ∅ else ({y.val} : Set X.left) := by
    classical
    ext z
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_iUnion]
    constructor
    · exact fun h => ⟨⟨z, h.1⟩, by simp [h.2]⟩
    · rintro ⟨y, hy⟩
      split at hy
      · contradiction
      · exact ⟨by rw [show z = y from hy]; exact y.property, by rwa [show z = y from hy]⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun y => by split; exact isClosed_empty; exact hs y

-- Near a mark, shrink the affine chart for the singleton to avoid all other marks.
private lemma marked_cartier [SmoothOfRelativeDimension 1 X.hom] :
    (marked X s hs).IsInvertible := by
  intro x
  by_cases h : x ∈ s
  · obtain ⟨U, hxU, hU⟩ := isInvertible_vanishingIdeal_of_smoothOfRelativeDimension_one
      X.hom (hs ⟨x, h⟩) x
    let W : X.left.Opens := ⟨_, (cut X s hs x).isOpen_compl⟩
    have hx : x ∈ W := fun t => t.2 rfl
    obtain ⟨V, hV, hxV, hle⟩ := exists_isAffineOpen_mem_and_subset (x := x)
      (U := U.1 ⊓ W) ⟨hxU, hx⟩
    refine ⟨⟨V, hV⟩, hxV, ?_⟩
    have he : (marked X s hs).ideal ⟨V, hV⟩ =
        (vanishingIdeal (X := X.left) ⟨{x}, hs ⟨x, h⟩⟩).ideal ⟨V, hV⟩ := by
      rw [marked, vanishingIdeal_ideal, vanishingIdeal_ideal]
      congr 1
      ext y
      have hy : hV.fromSpec y ∈ (V : Set X.left) := by rw [← hV.range_fromSpec]; exact ⟨y, rfl⟩
      exact ⟨fun a => Classical.byContradiction fun b => (hle hy).2 ⟨a, b⟩,
        fun a => by change hV.fromSpec y = x at a; change hV.fromSpec y ∈ s; rwa [a]⟩
    rw [he, ← map_ideal _ (show (⟨V, hV⟩ : X.left.affineOpens) ≤ U from hle.trans inf_le_left)]
    have hh := hU.map_of_flat (Scheme.Hom.flat_appLE (𝟙 X.left) U.2 hV
      (show V ≤ U.1 from hle.trans inf_le_left))
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp] at hh
    exact hh
  · obtain ⟨V, hV, hxV, hle⟩ := exists_isAffineOpen_mem_and_subset (x := x)
      (U := (marks X s hs).compl) h
    refine ⟨⟨V, hV⟩, hxV, 1, one_mem _, ?_⟩
    rw [Ideal.span_singleton_one, ideal_eq_top_of_disjoint_support]
    rw [marks_support]
    exact Set.disjoint_left.mpr fun _ hy => hle hy

private def pt (x : s) : Spec (X.left.residueField x) ⟶ (marked X s hs).subscheme :=
  IsClosedImmersion.lift (marked X s hs).subschemeι (X.left.fromSpecResidueField x) (by
    rw [ker_subschemeι, le_ker_iff_range_subset_support, marks_support,
      Scheme.range_fromSpecResidueField]
    exact Set.singleton_subset_iff.mpr x.property)

@[reassoc (attr := simp)] private lemma pt_fac (x : s) :
    pt X s hs x ≫ (marked X s hs).subschemeι = X.left.fromSpecResidueField x :=
  IsClosedImmersion.lift_fac _ _ _

private lemma pt_range (x : s) (z : (marked X s hs).subscheme) :
    z ∈ Set.range (pt X s hs x) ↔ (marked X s hs).subschemeι z = x := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [← Scheme.Hom.comp_apply, pt_fac, Scheme.fromSpecResidueField_apply]
  · intro h
    refine ⟨default, (marked X s hs).subschemeι.isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, pt_fac, Scheme.fromSpecResidueField_apply, h]

private lemma pt_mem (z : (marked X s hs).subscheme) : (marked X s hs).subschemeι z ∈ s := by
  change _ ∈ (s : Set X.left)
  rw [← marks_support X s hs, ← range_subschemeι]
  exact ⟨z, rfl⟩

private instance pt_open (x : s) : IsOpenImmersion (pt X s hs x) := by
  let i := (marked X s hs).subschemeι
  let V : X.left.Opens := ⟨_, (cut X s hs x).isOpen_compl⟩
  let U := i ⁻¹ᵁ V
  have he : Set.range (pt X s hs x) = Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    ext z
    rw [pt_range]
    exact ⟨fun h t => t.2 h, fun h => Classical.byContradiction fun a => h ⟨pt_mem X s hs z, a⟩⟩
  let j := IsOpenImmersion.lift U.ι (pt X s hs x) he.le
  have hj : j ≫ U.ι = pt X s hs x := IsOpenImmersion.lift_fac _ _ _
  have : IsClosedImmersion (j ≫ U.ι ≫ i) := by
    rw [← Category.assoc, hj, pt_fac]
    exact isClosed_singleton_iff_isClosedImmersion.mp (hs x)
  have : IsClosedImmersion j := IsClosedImmersion.of_comp j (U.ι ≫ i)
  have : Surjective j := ⟨fun y => by
    obtain ⟨z, hz⟩ := he.ge (Set.mem_range_self (f := U.ι) y)
    exact ⟨z, U.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hj, hz])⟩⟩
  have : IsIso j := isIso_of_isClosedImmersion_of_surjective j
  rw [← hj]
  infer_instance

private lemma sum_iso {ι : Type u} {Y : Scheme.{u}} {V : ι → Scheme.{u}} (p : ∀ i, V i ⟶ Y)
    [∀ i, IsOpenImmersion (p i)] (f : Y → ι) (h : ∀ i z, z ∈ Set.range (p i) ↔ f z = i) :
    IsIso (Sigma.desc p) := by
  have : IsOpenImmersion (Sigma.desc p) := isOpenImmersion_sigmaDesc _ _ fun i j hij =>
    Set.disjoint_left.mpr fun z a b => hij (((h i z).mp a).symm.trans ((h j z).mp b))
  apply (isIso_iff_isOpenImmersion_and_surjective _).mpr
  refine ⟨this, ⟨fun y => ?_⟩⟩
  obtain ⟨z, hz⟩ := (h (f y) y).mpr rfl
  exact ⟨Sigma.ι V (f y) z, by rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc, hz]⟩

private lemma marked_unramified [SmoothOfRelativeDimension 1 X.hom] [PerfectField k] :
    FormallyUnramified ((marked X s hs).subschemeι ≫ X.hom) := by
  have : IsIso (Sigma.desc (pt X s hs)) := sum_iso _ (fun z => ⟨_, pt_mem X s hs z⟩)
    fun x z => (pt_range X s hs x z).trans Subtype.ext_iff.symm
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @FormallyUnramified)
    (Sigma.desc (pt X s hs)),
    show Sigma.desc (pt X s hs) ≫ (marked X s hs).subschemeι ≫ X.hom = Sigma.desc (fun i => pt X s hs i ≫ (marked X s hs).subschemeι ≫ X.hom) from
      Sigma.hom_ext _ _ (fun _ => by simp)]
  apply IsZariskiLocalAtSource.sigmaDesc (P := @FormallyUnramified)
  intro x
  rw [pt_fac_assoc]
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  have : IsClosedImmersion (X.left.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp (hs x)
  have ht : LocallyOfFiniteType (X.left.fromSpecResidueField x ≫ X.hom) := by infer_instance
  rw [residueMap_eq] at ht ⊢
  let := scalars X x
  have : Algebra.FiniteType k (X.left.residueField x) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ht
  have : Module.Finite k (X.left.residueField x) := finite_of_finite_type_of_isJacobsonRing _ _
  exact (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mpr
    (Algebra.FormallyUnramified.of_isSeparable k (X.left.residueField x))

section Affine
variable {A B : Type u} [CommRing A] [CommRing B]

private def ringIdeal (J : (Spec (CommRingCat.of A)).IdealSheafData) : Ideal A :=
  (J.ideal ⟨⊤, isAffineOpen_top _⟩).map (Scheme.ΓSpecIso _).hom.hom

private lemma ringIdeal_le {J L : (Spec (CommRingCat.of A)).IdealSheafData} :
    ringIdeal J ≤ ringIdeal L ↔ J ≤ L := by
  constructor
  · intro h
    apply le_of_isAffine
    have e (I : (Spec (CommRingCat.of A)).IdealSheafData) :
        (ringIdeal I).map (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom = I.ideal ⟨⊤, isAffineOpen_top _⟩ := by
      rw [ringIdeal, Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id,
        CommRingCat.hom_id, Ideal.map_id]
    rw [← e, ← e L]
    exact Ideal.map_mono h
  · exact fun h => Ideal.map_mono (h _)

private lemma ringIdeal_ker (f : A →+* B) :
    ringIdeal (Spec.map (CommRingCat.ofHom f)).ker = RingHom.ker f := by
  rw [ringIdeal, Scheme.Hom.ker_apply]
  let g := CommRingCat.ofHom f
  have e : RingHom.ker (Spec.map g).appTop.hom =
      Ideal.comap (Scheme.ΓSpecIso _).hom.hom (RingHom.ker g.hom) := by
    rw [RingHom.comap_ker, ← CommRingCat.hom_comp, ← Scheme.ΓSpecIso_naturality,
      CommRingCat.hom_comp, RingHom.ker_comp_of_injective _ (ConcreteCategory.bijective_of_isIso _).1]
  change Ideal.map _ (RingHom.ker (Spec.map g).appTop.hom) = _
  rw [e]
  exact Ideal.map_comap_of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).hom).2 _

private lemma ringIdeal_comap (J : (Spec (CommRingCat.of A)).IdealSheafData) (f : A →+* B) :
    ringIdeal (J.comap (Spec.map (CommRingCat.ofHom f))) = (ringIdeal J).map f := by
  rw [ringIdeal, ideal_top_comap_of_isAffine, Ideal.map_map, ← CommRingCat.hom_comp,
    Scheme.ΓSpecIso_naturality, CommRingCat.hom_comp, ← Ideal.map_map]
  rfl

private abbrev zeroSection (A : Type u) [CommRing A] :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (PowerSeries A)) :=
  Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := A)))

private instance zero_closed : IsClosedImmersion (zeroSection A) :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (PowerSeries.constantCoeff (R := A))) PowerSeries.constantCoeff_surj

private lemma zero_ideal : ringIdeal (zeroSection A).ker = Ideal.span {PowerSeries.X} := by
  rw [zeroSection, ringIdeal_ker]
  ext
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

private lemma zero_cartier : (zeroSection A).ker.IsInvertible := by
  apply IsInvertible.of_isAffine
  rw [Scheme.Hom.ker_apply]
  have h : (ringIdeal (zeroSection A).ker).IsRegularPrincipal := by
    rw [zero_ideal]
    exact Ideal.isRegularPrincipal_span_singleton_of_isRegular
      ⟨PowerSeries.X_mul_injective, PowerSeries.mul_X_injective⟩
  have h' := h.map_of_bijective (f := (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries A))).inv.hom)
    (ConcreteCategory.bijective_of_isIso _)
  rwa [ringIdeal, Ideal.map_map, ← CommRingCat.hom_comp, Iso.hom_inv_id,
    CommRingCat.hom_id, Ideal.map_id, Scheme.Hom.ker_apply] at h'

end Affine

section Truncation
variable {K : Type u} [Field K]

private lemma disc_ideal (J : (Spec (CommRingCat.of (PowerSeries K))).IdealSheafData)
    (h : J ≤ (zeroSection K).ker)
    (hn : ¬ J ≤ (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries K) ^ 2})))).ker) :
    J = (zeroSection K).ker := by
  rw [← ringIdeal_le, zero_ideal] at h
  rw [← ringIdeal_le, ringIdeal_ker, Ideal.mk_ker] at hn
  obtain ⟨z, hz, hnz⟩ := Set.not_subset.mp hn
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp (h hz)
  have hw : IsUnit w := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro he
    obtain ⟨u, rfl⟩ := PowerSeries.X_dvd_iff.mpr he
    exact hnz (Ideal.mem_span_singleton.mpr ⟨u, by rw [pow_two, mul_assoc]⟩)
  apply le_antisymm
  · rwa [← ringIdeal_le, zero_ideal]
  · rw [← ringIdeal_le, zero_ideal, Ideal.span_singleton_le_iff_mem]
    exact (Ideal.mul_unit_mem_iff_mem _ hw).mp hz

private lemma reduced_spec {B : Type u} [CommRing B] (f : Spec (CommRingCat.of B) ⟶
    Spec (CommRingCat.of K)) [FormallyUnramified f] [LocallyOfFiniteType f] :
    _root_.IsReduced B := by
  let g := Spec.preimage f
  have hu : FormallyUnramified (Spec.map g) := by simp [g]; infer_instance
  have ht : LocallyOfFiniteType (Spec.map g) := by simp [g]; infer_instance
  let := g.hom.toAlgebra
  have : Algebra.FiniteType K B := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ht
  have : Algebra.FormallyUnramified K B :=
    (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mp hu
  exact Algebra.FormallyUnramified.isReduced_of_field K B

private lemma truncation_nonreduced :
    ¬ _root_.IsReduced (PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K) ^ 2}) := by
  intro h
  let q := Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries K) ^ 2})
  have hn : IsNilpotent (q PowerSeries.X) := ⟨2, by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)⟩
  have he := hn.eq_zero
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, pow_two] at he
  obtain ⟨z, hz⟩ := he
  have : (1 : PowerSeries K) = PowerSeries.X * z :=
    PowerSeries.X_mul_injective (by dsimp; rw [mul_one, ← mul_assoc, ← hz])
  simpa using congrArg PowerSeries.constantCoeff this

end Truncation

-- A closed subscheme of the base change that factors through the base change of Z
-- is formally unramified and locally of finite type over K, hence reduced.
private lemma truncated_reduced {T : Scheme.{u}} {K B : Type u} [Field K] [CommRing B]
    (f : T ⟶ Spec (CommRingCat.of k)) (j : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
    {Z : Scheme.{u}} (i : Z ⟶ T) [IsClosedImmersion i] [FormallyUnramified (i ≫ f)]
    [LocallyOfFiniteType (i ≫ f)] (d : Spec (CommRingCat.of B) ⟶ pullback j f)
    [hd : IsClosedImmersion d] (h : i.ker ≤ (d ≫ pullback.snd j f).ker) : _root_.IsReduced B := by
  let g := IsClosedImmersion.lift i (d ≫ pullback.snd j f) h
  have hg : g ≫ i = d ≫ pullback.snd j f := IsClosedImmersion.lift_fac _ _ _
  let a := pullback.lift (d ≫ pullback.fst j f) g (show _ = g ≫ i ≫ f by
    rw [← Category.assoc g, hg, Category.assoc, Category.assoc, pullback.condition])
  let b : pullback j (i ≫ f) ⟶ pullback j f := pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ i) (by rw [Category.assoc, pullback.condition])
  have he : a ≫ b = d := by
    apply pullback.hom_ext <;> simp [a, b, hg]
  have : IsClosedImmersion (a ≫ b) := he.symm ▸ ‹IsClosedImmersion d›
  have : IsClosedImmersion b := by
    have pb : IsPullback (pullback.snd j (i ≫ f)) b i (pullback.snd j f) :=
      IsPullback.of_bot (by rw [show b ≫ pullback.fst j f = pullback.fst j (i ≫ f) by simp [b]]
                            exact (IsPullback.of_hasPullback j (i ≫ f)).flip) (by simp [b])
        (IsPullback.of_hasPullback j f).flip
    exact MorphismProperty.of_isPullback pb inferInstance
  have : IsClosedImmersion a := IsClosedImmersion.of_comp a b
  have : FormallyUnramified a := by infer_instance
  have : FormallyUnramified (pullback.fst j (i ≫ f)) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  have : FormallyUnramified (a ≫ pullback.fst j (i ≫ f)) :=
    MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  exact reduced_spec (a ≫ pullback.fst j (i ≫ f))

private lemma marked_disc [SmoothOfRelativeDimension 1 X.hom] [PerfectField k]
    (x : s) (δ : Coordinate X x) :
    (marked X s hs).comap δ.disc.toCurve = (zeroSection (X.left.residueField x)).ker := by
  apply disc_ideal
  · rw [comap_le_ker_iff]
    change marked X s hs ≤ δ.disc.point.ker
    rw [δ.centre]
    rw [← pt_fac X s hs x]
    exact (ker_subschemeι _).symm.le.trans (Scheme.Hom.le_ker_comp _ _)
  · rw [comap_le_ker_iff]
    intro h
    -- Containment in (t²) would force the second truncation into the marked subscheme.
    have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
    have := marked_unramified X s hs
    have := δ.disc.isClosedImmersion 2
    apply truncation_nonreduced (K := X.left.residueField x)
    refine truncated_reduced X.hom (residueMap X x) (marked X s hs).subschemeι
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {(PowerSeries.X : PowerSeries (X.left.residueField x)) ^ 2}))) ≫ δ.disc.map) (hd := this) ?_
    rw [ker_subschemeι, Category.assoc]
    exact h

variable (R : CommAlgCat.{u} k)
private lemma zero_comap {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    (zeroSection A).ker.comap (Spec.map (CommRingCat.ofHom (PowerSeries.map f))) =
      (zeroSection B).ker := by
  apply le_antisymm <;> rw [← ringIdeal_le, ringIdeal_comap, zero_ideal, zero_ideal,
    Ideal.map_span, Set.image_singleton, PowerSeries.map_X]

private lemma disc_comap [SmoothOfRelativeDimension 1 X.hom] [PerfectField k]
    (x : s) (δ : Coordinate X x) :
    (ideal X R s hs).comap (discMap X x R δ) = (zeroSection (atPoint X x R)).ker := by
  let := scalars X x
  change ((marked X s hs).comap (family X (test R)).hom).comap (toFamily (K := X.left.residueField x) R δ.disc) = _
  rw [← comap_comp, toFamily_snd (K := X.left.residueField x), comap_comp, marked_disc X s hs x δ]
  exact zero_comap (algebraMap (X.left.residueField x) (atPoint X x R))

private lemma pb_range {P Y Z T : Scheme.{u}} {a : P ⟶ Y} {b : P ⟶ Z} {c : Y ⟶ T}
    {d : Z ⟶ T} (h : IsPullback a b c d) [IsOpenImmersion d] :
    Set.range a = c ⁻¹' Set.range d := by
  rw [← h.isoPullback_hom_fst]
  change Set.range (pullback.fst c d ∘ h.isoPullback.hom) = _
  rw [Set.range_comp, Set.range_eq_univ.mpr h.isoPullback.hom.surjective, Set.image_univ]
  exact IsOpenImmersion.range_pullbackFst _ _

private lemma sigma_range {ι : Type u} (V : ι → Scheme.{u}) (i : ι) (z : (∐ V : Scheme.{u})) :
    z ∈ Set.range (Sigma.ι V i) ↔ ((sigmaMk V).symm z).1 = i := by
  obtain ⟨⟨j,y⟩, rfl⟩ := (sigmaMk V).surjective z
  rw [Homeomorph.symm_apply_apply, sigmaMk_mk]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨rfl⟩ := (sigmaι_eq_iff V i j x y).mp h
    rfl
  · rintro rfl
    exact ⟨_, rfl⟩

-- The W j decompose Z and also decompose its pullback to the coproduct of the D j.
private lemma compare_sum {ι : Type u} {D : ι → Scheme.{u}} {Y Z : Scheme.{u}}
    (f : (∐ D) ⟶ Y) (i : Z ⟶ Y) {W : ι → Scheme.{u}} (p : ∀ j, W j ⟶ Z)
    (z : ∀ j, W j ⟶ D j) (hp : IsIso (Sigma.desc p))
    (h : ∀ j, IsPullback (p j) (z j) i (Sigma.ι D j ≫ f)) :
    IsIso (pullback.snd f i) := by
  let H := (IsPullback.of_hasPullback f i).flip
  let q (j : ι) := H.lift (p j) (z j ≫ Sigma.ι D j) (by rw [(h j).w, Category.assoc])
  have hq (j : ι) : IsPullback (q j) (z j) (pullback.fst f i) (Sigma.ι D j) :=
    (h j).of_right' H
  have (j : ι) : IsOpenImmersion (q j) := MorphismProperty.of_isPullback (hq j).flip inferInstance
  have : IsIso (Sigma.desc q) := sum_iso q (fun x => ((sigmaMk D).symm (pullback.fst f i x)).1)
    (fun j x => by rw [pb_range (hq j)]; exact sigma_range _ _ _)
  have e : Sigma.desc q ≫ pullback.snd f i = Sigma.desc p := by
    apply Sigma.hom_ext
    intro j
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
    exact H.lift_fst _ _ _
  rw [← e] at hp
  exact IsIso.of_isIso_comp_left (Sigma.desc q) _

private abbrev basePoint (x : s) : Spec (CommRingCat.of (atPoint X x R)) ⟶
    Spec (X.left.residueField x) :=
  Spec.map (CommRingCat.ofHom (algebraMap (X.left.residueField x) (atPoint X x R)))

-- The two projections from the centre are induced by the tensor product inclusions.
private lemma zero_tensor (x : s) (δ : Coordinate X x) :
    IsPullback (zeroSection (atPoint X x R) ≫ discMap X x R δ) (basePoint X s R x)
      (family X (test R)).hom (X.left.fromSpecResidueField x) := by
  let := scalars X x
  have he : (zeroSection (atPoint X x R) ≫ discMap X x R δ) ≫ (family X (test R)).hom =
      basePoint X s R x ≫ X.left.fromSpecResidueField x := by
    rw [Category.assoc, ← δ.centre]
    exact zero_toCurve (K := X.left.residueField x) R δ.disc
  apply IsPullback.of_right _ he (IsPullback.of_hasPullback (test R).hom X.hom)
  rw [residueMap_eq]
  let u := Algebra.TensorProduct.includeRight (R := k) (A := X.left.residueField x) (B := R)
  have ht : (zeroSection (atPoint X x R) ≫ discMap X x R δ) ≫ projection X (test R) =
      Spec.map (CommRingCat.ofHom u.toRingHom) := by
    rw [Category.assoc]
    unfold discMap
    rw [toFamily_fst]
    unfold zeroSection toTest
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact PowerSeries.constantCoeff_C _
  rw [ht]
  exact (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct k (X.left.residueField x) R)).flip

private lemma divisor_iso [SmoothOfRelativeDimension 1 X.hom] [PerfectField k]
    (δ : ∀ x : s, Coordinate X x) :
    IsIso (pullback.snd (discs X R s δ).hom (ideal X R s hs).subschemeι) := by
  let H := isPullback_comap (marked X s hs) (family X (test R)).hom
  let i := (ideal X R s hs).subschemeι
  let m := ((marked X s hs).comapIso (family X (test R)).hom).hom ≫
    pullback.snd (family X (test R)).hom (marked X s hs).subschemeι
  have H' : IsPullback i m (family X (test R)).hom (marked X s hs).subschemeι := H
  let z (x : s) := zeroSection (atPoint X x R)
  have hp (x : s) : IsPullback (z x ≫ discMap X x R (δ x)) (basePoint X s R x)
      (family X (test R)).hom (pt X s hs x ≫ (marked X s hs).subschemeι) := by
    rw [pt_fac]; exact zero_tensor X s R x (δ x)
  let p (x : s) := H'.lift (z x ≫ discMap X x R (δ x)) (basePoint X s R x ≫ pt X s hs x)
    (by rw [(hp x).w, Category.assoc])
  have sq (x : s) : IsPullback (p x) (basePoint X s R x) m (pt X s hs x) :=
    (hp x).of_right' H'
  have (x : s) : IsOpenImmersion (p x) := MorphismProperty.of_isPullback (sq x).flip inferInstance
  have hpiso : IsIso (Sigma.desc p) := sum_iso p (fun y => ⟨_, pt_mem X s hs (m y)⟩)
    fun x y => by
      rw [pb_range (sq x)]
      exact (pt_range X s hs x (m y)).trans Subtype.ext_iff.symm
  apply compare_sum (D := fun x : s => whole X x R) _ _ p z hpiso
  intro x
  rw [ι_discs]
  apply IsPullback.flip
  apply isPullback_of_isClosedImmersion
  · exact (H'.lift_fst _ _ _).symm
  · rw [ker_subschemeι, disc_comap X s hs R x (δ x)]

private lemma sigma_cover {ι : Type u} (V : ι → Scheme.{u}) :
    ⨆ i, (Sigma.ι V i).opensRange = ⊤ := by
  apply top_le_iff.mp
  intro y _
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨_, (sigma_range V _ y).mpr rfl⟩

private lemma discs_cartier [SmoothOfRelativeDimension 1 X.hom] [PerfectField k]
    (δ : ∀ x : s, Coordinate X x) :
    ((ideal X R s hs).comap (discs X R s δ).hom).IsInvertible := by
  apply IsInvertible.of_iSup_opensRange_eq_top _ (sigma_cover (fun x : s => whole X x R))
  intro x
  rw [← comap_comp, ι_discs, disc_comap X s hs R x (δ x)]
  exact zero_cartier

private lemma discs_affine [IsSeparated X.hom] (δ : ∀ x : s, Coordinate X x) :
    IsAffineHom (discs X R s δ).hom := by
  have : IsSeparated (projection X (test R)) :=
    inferInstanceAs (IsSeparated (pullback.fst (test R).hom X.hom))
  have (x : s) : IsAffine (whole X x R) := inferInstanceAs
    (IsAffine (Spec (CommRingCat.of (PowerSeries (atPoint X x R)))))
  have : IsAffine (discs X R s δ).left := inferInstanceAs
    (IsAffine (∐ fun x : s => whole X x R))
  have : IsAffine (test R).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  exact IsAffineHom.of_comp _ (projection X (test R))

private lemma ideal_cartier [SmoothOfRelativeDimension 1 X.hom] :
    (ideal X R s hs).IsInvertible := by
  have : Flat (test R).hom := Flat.of_field k _
  have : Flat (family X (test R)).hom := inferInstanceAs (Flat (pullback.snd (test R).hom X.hom))
  exact (marked_cartier X s hs).comap_of_flat _

private lemma away_range : Set.range (away X R s hs).hom =
    ((ideal X R s hs).support : Set (curve X R))ᶜ := by
  rw [ideal, coe_support_comap, coe_support_vanishingIdeal]
  exact Scheme.Opens.range_ι ((family X (test R)).hom ⁻¹ᵁ (marks X s hs).compl)

private lemma puncture_range {L : CommRingCat.{u}} (A : CommAlgCat.{u} L) :
    Set.range (puncture A).left = ((zeroSection A).ker.support :
      Set (Spec (CommRingCat.of (PowerSeries A))))ᶜ := by
  rw [Scheme.Hom.support_ker, (zeroSection A).isClosedEmbedding.isClosed_range.closure_eq]
  change Set.range (PrimeSpectrum.comap (algebraMap (PowerSeries A) (LaurentSeries A))) =
    (Set.range (PrimeSpectrum.comap (PowerSeries.constantCoeff (R := A))))ᶜ
  have hk : RingHom.ker (PowerSeries.constantCoeff (R := A)) = Ideal.span {PowerSeries.X} := by
    ext
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  rw [PrimeSpectrum.localization_away_comap_range (LaurentSeries A) PowerSeries.X,
    PrimeSpectrum.basicOpen_eq_zeroLocus_compl,
    range_comap_of_surjective _ _ PowerSeries.constantCoeff_surj, hk, PrimeSpectrum.zeroLocus_span]

private lemma inclusion_open : IsOpenImmersion (inclusion X R s) := by
  have (x : s) : IsOpenImmersion (puncture (atPoint X x R)).left :=
    IsOpenImmersion.of_isLocalization (R := PowerSeries (atPoint X x R))
      (S := LaurentSeries (atPoint X x R)) PowerSeries.X
  unfold inclusion
  apply isOpenImmersion_sigmaDesc
  intro x y hxy
  apply Set.disjoint_left.mpr
  rintro _ ⟨a, rfl⟩ ⟨b, h⟩
  let V (i : s) := whole X i R
  have e := (sigma_range V y (Sigma.ι V x ((puncture (atPoint X x R)).left a))).mp ⟨_, h⟩
  exact hxy (((sigma_range V x _).mp (Set.mem_range_self _)).symm.trans e)

private lemma overlap_range [SmoothOfRelativeDimension 1 X.hom] [PerfectField k]
    (δ : ∀ x : s, Coordinate X x) :
    (discs X R s δ).hom ⁻¹' Set.range (away X R s hs).hom = Set.range (inclusion X R s) := by
  let V (i : s) := whole X i R
  let W (i : s) := FamilyDisc.punctured X i R
  have e (x : s) : (discMap X x R (δ x)) ⁻¹' Set.range (away X R s hs).hom =
      Set.range (puncture (atPoint X x R)).left := by
    rw [away_range, Set.preimage_compl, ← coe_support_comap, disc_comap X s hs R x (δ x)]
    exact (puncture_range _).symm
  have ed (x : s) (y : V x) : (discs X R s δ).hom (Sigma.ι V x y) = discMap X x R (δ x) y :=
    congrArg (fun f : V x ⟶ curve X R => f y) (ι_discs X R s δ x)
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨⟨x,y⟩, rfl⟩ := (sigmaMk V).surjective z
    rw [sigmaMk_mk, Set.mem_preimage, ed] at hz
    obtain ⟨b, hb⟩ := (e x).le hz
    refine ⟨Sigma.ι W x b, ?_⟩
    rw [sigmaMk_mk, ← Scheme.Hom.comp_apply, ι_inclusion, Scheme.Hom.comp_apply, hb]
  · rintro _ ⟨z, rfl⟩
    obtain ⟨⟨x,y⟩, rfl⟩ := (sigmaMk W).surjective z
    rw [sigmaMk_mk, Set.mem_preimage, ← Scheme.Hom.comp_apply, ι_inclusion,
      Scheme.Hom.comp_apply, ed]
    exact (e x).ge ⟨y, rfl⟩

/-- The punctured discs form the overlap of the discs and the complement of the marks
in the Cartier diagram over any affine test scheme. -/
theorem cartierDiagramStatement : CartierDiagramStatement.{u} := by
  intro k _ _ X _ _ R s hs δ
  have hopen : IsOpenImmersion (away X R s hs).hom := inferInstanceAs
    (IsOpenImmersion ((family X (test R)).hom ⁻¹ᵁ (marks X s hs).compl).ι)
  have hj : IsOpenImmersion (inclusion X R s) := inclusion_open X s R
  have he := overlap_range X s hs R δ
  have hsub : Set.range (punctures X R s δ).hom ⊆ Set.range (away X R s hs).hom := by
    rintro _ ⟨y, rfl⟩
    exact he.ge ⟨y, rfl⟩
  let i := IsOpenImmersion.lift (away X R s hs).hom (punctures X R s δ).hom hsub
  have hi : i ≫ (away X R s hs).hom = (punctures X R s δ).hom := IsOpenImmersion.lift_fac _ _ _
  refine ⟨Over.homMk i hi, ideal_cartier X s hs R, hopen, ?_, discs_affine X s R δ,
    discs_cartier X s hs R δ, divisor_iso X s hs R δ, ?_⟩
  · exact TopologicalSpace.Opens.ext (away_range X s hs R)
  · exact IsOpenImmersion.isPullback i (inclusion X R s) (away X R s hs).hom
      (discs X R s δ).hom hi.symm (TopologicalSpace.Opens.ext he)

end Langlands.Ngo.FamilyDisc
