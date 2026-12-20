import Langlands.Endoscopy.Tempered.ExponentialHaarStatement
import Langlands.Endoscopy.Tempered.ExponentialFactorProof

/-! # A common finite coset partition for the two Haar measures -/

noncomputable section
open scoped Topology NNReal Pointwise
namespace Langlands.Endoscopy.Tempered
open MeasureTheory Filter

universe f g y v

namespace ExponentialHaar

variable {Y : Type y} [NormedAddCommGroup Y]
    {F : Type f} [NontriviallyNormedField F] [NormedSpace F Y]

private theorem small (F : Type f) [NontriviallyNormedField F] [NormedSpace F Y]
    {L : AddSubgroup Y} (hc : IsCompact (L : Set Y)) {W : Set Y} (hw : W ∈ 𝓝 0) :
    ∃ t : Fˣ, (scaledSubgroup L t : Set Y) ⊆ W := by
  obtain ⟨D, hd, hdo, hd₀⟩ := mem_nhds_iff.mp hw
  have hsub : ({0} : Set F) ×ˢ (L : Set Y) ⊆ (fun p : F × Y => p.1 • p.2) ⁻¹' D := by
    rintro ⟨a, x⟩ ⟨ha, -⟩
    change a = 0 at ha
    change a • x ∈ D
    rwa [ha, zero_smul]
  obtain ⟨A, B, ho, -, ha, hb, hab⟩ := generalized_tube_lemma isCompact_singleton hc
    (hdo.preimage (continuous_fst.smul continuous_snd)) hsub
  obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (ha (Set.mem_singleton 0)))
  obtain ⟨a, ha₀, har⟩ := NormedField.exists_norm_lt F hr
  let t := Units.mk0 a (norm_pos_iff.mp ha₀)
  refine ⟨t, fun x hx => hd ?_⟩
  have h : (t : F) • (t⁻¹ • x) ∈ D :=
    hab (a := (a, t⁻¹ • x)) ⟨hrA (by simpa [Metric.mem_ball]), hb hx⟩
  rwa [← Units.smul_def, smul_inv_smul] at h

private theorem scaled {L : AddSubgroup Y} (ho : IsOpen (L : Set Y))
    (hc : IsCompact (L : Set Y)) (t : Fˣ) :
    IsOpen (scaledSubgroup L t : Set Y) ∧ IsCompact (scaledSubgroup L t : Set Y) := by
  have h : (scaledSubgroup L t : Set Y) = Homeomorph.smul t '' (L : Set Y) := by
    ext x
    change t⁻¹ • x ∈ L ↔ ∃ y ∈ L, t • y = x
    constructor
    · exact fun hx => ⟨_, hx, smul_inv_smul _ _⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [inv_smul_smul]
  rw [h]
  exact ⟨(Homeomorph.smul t).isOpenMap _ ho, hc.image (Homeomorph.smul t).continuous⟩

private theorem stable {U : Set Y} (ho : IsOpen U) (hc : IsCompact U) :
    ∃ W ∈ 𝓝 (0 : Y), ∀ x ∈ U, ∀ y ∈ W, x + y ∈ U := by
  have hsub : U ×ˢ ({0} : Set Y) ⊆ (fun p : Y × Y => p.1 + p.2) ⁻¹' U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change y = 0 at hy
    change x + y ∈ U
    rwa [hy, add_zero]
  obtain ⟨A, W, -, hw, ha, hb, hab⟩ := generalized_tube_lemma hc isCompact_singleton
    (ho.preimage (continuous_fst.add continuous_snd)) hsub
  exact ⟨W, hw.mem_nhds (hb (Set.mem_singleton 0)), fun x hx y hy =>
    hab (a := (x, y)) ⟨ha hx, hy⟩⟩

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Y] [BorelSpace Y]

/-- Count the same cosets on both sides of the chart. -/
private theorem compare (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure Y)
    [ν.IsAddHaarMeasure] (e : OpenPartialHomeomorph Y G)
    {B : AddSubgroup Y} (hBo : IsOpen (B : Set Y)) (hBe : (B : Set Y) ⊆ e.source)
    {U : Set Y} (hc : IsCompact U) (he : U ⊆ e.source)
    (hstable : ∀ x ∈ U, ∀ y ∈ B, x + y ∈ U)
    (htr : ∀ x ∈ U, (fun y => e (x + y)) '' (B : Set Y) =
      (fun y => e x * e y) '' (B : Set Y)) :
    μ.real (e '' U) * ν.real (B : Set Y) = ν.real U * μ.real (e '' (B : Set Y)) := by
  classical
  let p := QuotientAddGroup.mk' B
  have hp : IsLocallyConstant p := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have h : {y : Y | y - x ∈ B} ∈ 𝓝 x :=
      (hBo.preimage (continuous_id.sub continuous_const)).mem_nhds (by simp)
    filter_upwards [h] with y hy using QuotientAddGroup.eq_iff_sub_mem.mpr hy
  let Q := p '' U
  let : TopologicalSpace (Y ⧸ B) := ⊥
  let : DiscreteTopology (Y ⧸ B) := ⟨rfl⟩
  let : Fintype Q := (hc.image hp.continuous).finite_of_discrete.fintype
  let C (q : Q) := {x | p x = q.val}
  have hex (q : Q) : ∃ x ∈ U, p x = q.val := q.property
  choose r hr hrq using hex
  have hC (q : Q) : C q = r q +ᵥ (B : Set Y) := by
    ext x
    change p x = q.val ↔ ∃ y ∈ B, r q + y = x
    rw [← hrq]
    constructor
    · intro h
      exact ⟨x - r q, QuotientAddGroup.eq_iff_sub_mem.mp h, add_sub_cancel _ _⟩
    · rintro ⟨y, hy, rfl⟩
      exact QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa using hy)
  have hCU (q : Q) : C q ⊆ U := by
    rw [hC]
    rintro _ ⟨y, hy, rfl⟩
    exact hstable _ (hr q) y hy
  have hU : U = ⋃ q, C q := by
    refine Set.Subset.antisymm (fun x hx => ?_) (Set.iUnion_subset hCU)
    exact Set.mem_iUnion.mpr ⟨⟨p x, x, hx, rfl⟩, rfl⟩
  have hd : Pairwise (Function.onFun Disjoint C) := by
    intro q q' hne
    exact Set.disjoint_left.mpr fun x hx hx' =>
      hne (Subtype.ext ((show p x = q.val from hx).symm.trans hx'))
  have hd' : Pairwise (Function.onFun Disjoint (fun q => e '' C q)) := by
    intro q q' hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have h := e.injOn (he (hCU q' hy)) (he (hCU q hx)) hyx
    exact Set.disjoint_left.mp (hd hne) hx (h ▸ hy)
  have heC (q : Q) : e '' C q = e (r q) • (e '' (B : Set Y)) := by
    rw [hC]
    change e '' ((fun y => r q + y) '' (B : Set Y)) =
      (fun z => e (r q) * z) '' (e '' (B : Set Y))
    rw [Set.image_image, Set.image_image]
    exact htr _ (hr q)
  have hν : ν U = Fintype.card Q * ν (B : Set Y) := by
    rw [hU, measure_iUnion hd (fun q => by rw [hC]; exact hBo.measurableSet.const_vadd _),
      tsum_fintype]
    simp [hC, measure_vadd]
  have hμ : μ (e '' U) = Fintype.card Q * μ (e '' (B : Set Y)) := by
    have hm := (e.isOpen_image_of_subset_source hBo hBe).measurableSet
    rw [hU, Set.image_iUnion, measure_iUnion hd' (fun q => by
      rw [heC]; exact hm.const_smul _), tsum_fintype]
    simp [heC, measure_smul]
  simp only [Measure.real_def, hμ, hν, ENNReal.toReal_mul]
  exact mul_right_comm _ _ _

omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem conj (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (e : OpenPartialHomeomorph Y G) (U : Set Y) (a : G) :
    μ ((fun x => a * e x * a⁻¹) '' U) = μ (e '' U) := by
  have h : (fun x => a * e x * a⁻¹) '' U = (fun z => z * a) ⁻¹' (a • (e '' U)) := by
    ext z
    change (∃ x ∈ U, a * e x * a⁻¹ = z) ↔ ∃ w ∈ e '' U, a * w = z * a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, (inv_mul_cancel_right _ _).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
      exact ⟨x, hx, by rw [he, mul_inv_cancel_right]⟩
  rw [h, measure_preimage_mul_right, measure_smul]

end ExponentialHaar

open ExponentialHaar in
/-- Normalize the group measure once on a reference lattice and compare both
sets with a finer lattice common to them. -/
theorem exponentialLeftHaar :
  ∀ {F : Type f} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
    {A : Type v} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y]
    [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [ν.IsAddHaarMeasure]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G) (L : AddSubgroup Y),
    Topology.IsEmbedding i → 0 ∈ e.source → e 0 = 1 →
    (∀ x ∈ e.source, ρ (e x) = NormedSpace.exp (i x)) →
    IsOpen (L : Set Y) → IsCompact (L : Set Y) →
    ∃ c : ℝ≥0, 0 < c ∧ ∃ V ∈ 𝓝 (0 : Y), V ⊆ e.source ∧
      ∀ U ⊆ V, IsOpen U → IsCompact U →
        (c • μ).real (e '' U) = ν.real U := by
  intro F _ _ _ A _ _ _ G _ _ _ _ _ μ _ Y _ _ _ _ _ ν _ i ρ e L hi he h₀ hrep ho hc
  obtain ⟨V, hv, hV, htr⟩ := exponentialFactor i ρ e L (0 : Y →L[F] Y)
    hi he h₀ hrep ho hc (fun _ => rfl) (fun _ _ => L.zero_mem)
  obtain ⟨s, hs⟩ := small F hc hv
  let M := scaledSubgroup L s
  obtain ⟨hMo, hMc⟩ := scaled ho hc s
  have hMe : (M : Set Y) ⊆ e.source := hs.trans hV
  have hν : 0 < ν.real (M : Set Y) :=
    ENNReal.toReal_pos (hMo.measure_pos ν ⟨0, M.zero_mem⟩).ne' hMc.measure_ne_top
  have hμ : 0 < μ.real (e '' (M : Set Y)) :=
    ENNReal.toReal_pos ((e.isOpen_image_of_subset_source hMo hMe).measure_pos μ
      ⟨e 0, 0, M.zero_mem, rfl⟩).ne'
      (hMc.image_of_continuousOn (e.continuousOn.mono hMe)).measure_ne_top
  let c : ℝ≥0 := ⟨_, (div_pos hν hμ).le⟩
  refine ⟨c, div_pos hν hμ, V, hv, hV, ?_⟩
  intro U hU hUo hUc
  obtain ⟨W, hw, hstable⟩ := stable hUo hUc
  obtain ⟨t, ht⟩ := small F hc (inter_mem hw (hMo.mem_nhds M.zero_mem))
  let B := scaledSubgroup L t
  obtain ⟨hBo, hBc⟩ := scaled ho hc t
  have hBM : B ≤ M := fun _ h => (ht h).2
  have hBV : (B : Set Y) ⊆ V := fun _ h => hs (hBM h)
  have hB : 0 < ν.real (B : Set Y) :=
    ENNReal.toReal_pos (hBo.measure_pos ν ⟨0, B.zero_mem⟩).ne' hBc.measure_ne_top
  have hcomp {T : Set Y} := compare μ ν e hBo (hBV.trans hV) (U := T)
  have hu := hcomp hUc (hU.trans hV)
    (fun x hx y hy => hstable x hx y (ht hy).1)
    (fun x hx => ((htr t hBV).1 x (hU hx)).2)
  have hm := hcomp hMc hMe (fun _ hx _ hy => M.add_mem hx (hBM hy))
    (fun x hx => ((htr t hBV).1 x (hs hx)).2)
  have heq : (↑c : ℝ) * μ.real (e '' U) = ν.real U := by
    change ν.real (M : Set Y) / μ.real (e '' (M : Set Y)) * μ.real (e '' U) = _
    rw [div_mul_eq_mul_div, div_eq_iff hμ.ne']
    apply mul_right_cancel₀ hB.ne'
    rw [mul_assoc, hu, mul_assoc (ν.real U) (μ.real _), hm, mul_left_comm]
  simpa only [Measure.real_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal] using heq

open ExponentialHaar in
/-- Two-sided invariance gives the same normalization after conjugation. -/
theorem exponentialHaar : ExponentialHaarStatement.{f,g,y,v} := by
  intro F _ _ _ A _ _ _ G _ _ _ _ _ μ _ _ Y _ _ _ _ _ ν _ i ρ e L hi he h₀ hrep ho hc
  obtain ⟨c,hc',V,hv,hV,h⟩ := exponentialLeftHaar μ ν i ρ e L hi he h₀ hrep ho hc
  refine ⟨c,hc',V,hv,hV,?_⟩
  intro U hu huo huc
  refine ⟨h U hu huo huc,?_⟩
  intro a
  simpa only [Measure.real_def, Measure.smul_apply, conj μ] using h U hu huo huc

end Langlands.Endoscopy.Tempered
