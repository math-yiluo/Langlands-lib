import Langlands.Global.HermitianPlaneLift
import Langlands.Global.HermitianFrameProduct

/-! # Translation between levels on the summand with invertible pivots -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Langlands.Shimura Set MeasureTheory MeasureTheory.Measure
namespace Langlands.Global.WeilSiegel

variable {R D ι : Type} [CommRing R] [Ring D] [Algebra R D]
    {σ : AlgebraInvolution R D} {e : R} {φ : D → D}
local notation "V" => ((ι → D) × D × D)

/-- A reciprocal for the adjoint of the middle coordinate on one summand. -/
def IsPlaneReciprocal (σ : AlgebraInvolution R D) (e : R) (I : AddSubgroup D) (φ : D → D) : Prop :=
  ∀ y : D, y - 1 ∈ I → φ y - 1 ∈ I ∧ e • (σ y * φ y) = e • (1:D)

/-- Translation of the last coordinate, depending only on the middle one. -/
def planeShift (φ : D → D) (a : D) (v : V) : V := (v.1,v.2.1,φ v.2.1 * a + v.2.2)

theorem planeShift_cancel (φ : D → D) (a : D) (v : V) : planeShift φ (-a) (planeShift φ a v) = v := by
  simp [planeShift]

section Topology
variable [TopologicalSpace D] [IsTopologicalRing D]

theorem continuous_planeShift (hφ : Continuous φ) (a : D) : Continuous (planeShift (ι := ι) φ a) := by
  unfold planeShift
  fun_prop

variable [T2Space D]

/-- Extend the inverse by first cutting off the perturbation away from the
clopen grid. Compactness of the possible inverse errors gives continuity. -/
theorem HasPlanePivot.exists_reciprocal [ContinuousConstSMul R D] {I : AddSubgroup D}
    (h : HasPlanePivot e I) (he : e * e = e) (hp : ∀ x ∈ I, e • x ∈ I)
    (hs : ∀ x ∈ I, σ x ∈ I) (hσ : Continuous σ) (hc : IsCompact (I : Set D))
    (ho : IsOpen (I : Set D)) : ∃ φ : D → D, Continuous φ ∧ IsPlaneReciprocal σ e I φ := by
  classical
  let f (y : D) := (1:D) + e • (I : Set D).indicator id (y - 1)
  have hf : Continuous f := by
    have hI : IsClopen (I : Set D) := ⟨hc.isClosed,ho⟩
    exact continuous_const.add ((hI.continuous_indicator continuous_id).comp
      (continuous_id.sub continuous_const) |>.const_smul e)
  have ht (y : D) : ∃ t : Dˣ, (t:D) = f y ∧ (↑t⁻¹:D) - 1 ∈ I := by
    apply h
    · rw [show f y - 1 = e • (I : Set D).indicator id (y - 1) from add_sub_cancel_left _ _]
      apply hp
      by_cases hy : y-1 ∈ I
      · rwa [indicator_of_mem hy,id]
      · rw [indicator_of_notMem hy]; exact I.zero_mem
    · simp only [f,add_sub_cancel_left,smul_smul,he]
  choose t ht hi using ht
  let g (y : D) : I := ⟨(↑(t y)⁻¹:D) - 1,hi y⟩
  have hg : Continuous g := by
    let : CompactSpace I := isCompact_iff_compactSpace.mp hc
    apply continuous_of_isClosed_graph
    have hgr : Function.graph g = {p : D × I | f p.1 * ((p.2:D) + 1) = 1} := by
      ext ⟨y,z⟩
      change g y = z ↔ f y * ((z:D) + 1) = 1
      rw [← ht]
      constructor
      · rintro rfl; simp [g]
      · intro h'
        apply Subtype.ext
        change (↑(t y)⁻¹:D) - 1 = _
        apply sub_eq_iff_eq_add.mpr
        apply (t y).isUnit.mul_left_cancel
        rw [Units.mul_inv,h']
    rw [hgr]
    exact isClosed_eq (by fun_prop) continuous_const
  refine ⟨fun y => σ ((g y:D) + 1),hσ.comp ((continuous_subtype_val.comp hg).add continuous_const),?_⟩
  intro y hy
  simp only [g,sub_add_cancel]
  constructor
  · rw [← σ.apply_one,← σ.linear.map_sub]
    exact hs _ (hi y)
  · have hy' : e • y = e • (t y:D) := by
      rw [ht,show f y = 1 + e • (y-1) by simp [f,hy],smul_add,smul_smul,he,smul_sub]
      abel
    rw [← smul_mul_assoc,← σ.apply_smul,hy',σ.apply_smul,smul_mul_assoc,← σ.apply_mul,
      Units.inv_mul,σ.apply_one]

variable [LocallyCompactSpace D] [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
    [Fintype ι]

theorem measurePreserving_planeShift (hφ : Continuous φ) (a : D) (μ : Measure V) [μ.IsAddHaarMeasure] :
    MeasurePreserving (planeShift φ a) μ μ := by
  let dx : Measure (ι → D) := addHaar
  let dy : Measure D := addHaar
  let : dx.IsAddHaarMeasure := inferInstanceAs (addHaar (G := ι → D)).IsAddHaarMeasure
  let : dy.IsAddHaarMeasure := inferInstanceAs (addHaar (G := D)).IsAddHaarMeasure
  obtain ⟨η,hη,rfl⟩ := exists_addHaar_prod_right dx μ
  obtain ⟨dz,hz,rfl⟩ := exists_addHaar_prod_right dy η
  have hp : MeasurePreserving (fun p : D × D => (p.1,φ p.1 * a + p.2)) (dy.prod dz) (dy.prod dz) :=
    (MeasurePreserving.id dy).skew_product (g := fun y z => φ y * a + z)
      (by unfold Function.uncurry; exact (by fun_prop : Continuous _).measurable)
      (Filter.Eventually.of_forall fun y => (measurePreserving_add_left dz _).map_eq)
  exact (MeasurePreserving.id dx).prod hp
end Topology

variable [Fintype ι] {O : Subring D} {n : ℕ} {c u : ι → D}
    {J : AddSubgroup (Option ι → Option ι → D)} {b d : D}
local notation "I" => frameScaledOrder O n

theorem IsPlaneReciprocal.shift_value {L : AddSubgroup D} (h : IsPlaneReciprocal σ e L φ)
    (c : ι → D) {a : D} (ha : e • a = a) (v : V) (hv : v.2.1 - 1 ∈ L) :
    extendedFramePair σ c (planeShift φ a v) (planeShift φ a v) = extendedFramePair σ c v v + (a + σ a) := by
  have ht : σ v.2.1 * (φ v.2.1 * a) = a := by
    rw [← mul_assoc]
    calc
      _ = (σ v.2.1 * φ v.2.1) * (e • a) := by rw [ha]
      _ = a := by rw [mul_smul_comm,← smul_mul_assoc,(h _ hv).2,smul_mul_assoc,one_mul,ha]
  have hs : σ (φ v.2.1 * a) * v.2.1 = σ a := by
    simpa only [σ.apply_mul,σ.apply_apply] using congrArg σ ht
  simp only [extendedFramePair,planeShift,σ.apply_add,mul_add,add_mul,ht,hs]
  abel

namespace IsPlaneCongruenceLevel
variable [DecidableEq ι] (H : IsPlaneCongruenceLevel σ c u O n J) (hc : ∀ i, σ (c i) = c i)
    (he : HasPlanePivot e (frameScaledOrder O n)) (hφ : IsPlaneReciprocal σ e (frameScaledOrder O n) φ)
include hc he hφ

theorem shift_maps (hb : b ∈ O) (hd : d ∈ O) (hbd : e • (b-d) = b-d) :
    MapsTo (planeShift φ (σ (b-d))) (H.orbit b) (H.orbit d) := by
  intro v hv
  have hx := H.orbit_sub hb hv
  have hy : v.2.1 - 1 ∈ I := hx.2.1
  have ha : e • σ (b-d) = σ (b-d) := by rw [← σ.apply_smul,hbd]
  apply (H.mem_orbit_iff hc hd he _).mpr
  refine ⟨⟨hx.1,hy,?_⟩,?_,?_⟩
  · have hs := mul_mem_frameScaledOrder (hφ _ hy).1 (H.stable (O.sub_mem hb hd))
    change φ v.2.1 * σ (b-d) + v.2.2 - -σ d ∈ I
    have hr : φ v.2.1 * σ (b-d) + v.2.2 - -σ d =
        (φ v.2.1 - 1) * σ (b-d) + (v.2.2 - -σ b) := by
      rw [sub_mul,one_mul,σ.linear.map_sub]; abel
    rw [hr]; exact (I).add_mem hs hx.2.2
  · rw [hφ.shift_value c ha v hy,H.orbit_value hv,σ.apply_apply,σ.linear.map_sub]; abel
  · have hs : (1-e) • σ (b-d) = 0 := by rw [sub_smul,one_smul,ha,sub_self]
    have hf : (1-e) • planeLevelVector (ι := ι) σ d = (1-e) • planeLevelVector σ b := by
      rw [σ.linear.map_sub,smul_sub,sub_eq_zero] at hs
      simp [planeLevelVector,hs]
    obtain ⟨g,hg,rfl⟩ := hv
    refine ⟨_,⟨g,hg,rfl⟩,?_⟩
    change (1-e) • g.val (planeLevelVector σ d) = _
    rw [← map_smul,hf,map_smul]
    simp only [planeShift,Prod.smul_mk,smul_add,← mul_smul_comm,hs,mul_zero,zero_add]
    rfl

theorem shift_preimage (hb : b ∈ O) (hd : d ∈ O) (hbd : e • (b-d) = b-d) :
    planeShift φ (σ (b-d)) ⁻¹' H.orbit d = H.orbit b := by
  ext x
  refine ⟨fun hx => ?_,fun hx => H.shift_maps hc he hφ hb hd hbd hx⟩
  have hdb : e • (d-b) = d-b := by rw [← neg_sub b d,smul_neg,hbd]
  have hy := H.shift_maps hc he hφ hd hb hdb hx
  rwa [← neg_sub b d,σ.linear.map_neg,planeShift_cancel] at hy

end IsPlaneCongruenceLevel
end Langlands.Global.WeilSiegel
