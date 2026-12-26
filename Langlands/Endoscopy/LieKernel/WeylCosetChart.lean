import Langlands.Endoscopy.LieKernel.WeylExpChart
import Langlands.Analysis.Local.CompactOpenQuotientChart
import Langlands.Analysis.Local.WeylChartCoordinates

/-! # The coset chart of the quotient by a centralizer

For a group `G` with an exponential chart `e` from a normed space `Y = 𝔱 ⊕ 𝔮` and a closed
subgroup `H` whose exponential coordinates near `1` are the small elements of `𝔱`, the map
`w ↦ H e(w)` on a small ball of `𝔮` is an open embedding into `H \ G`, and it carries a
constant multiple of Haar measure on `𝔮` to any compatible quotient measure. -/

noncomputable section
open scoped Topology NNReal ENNReal

namespace Langlands.Endoscopy.LieKernel.WeylCosetChart

open Filter Set Metric MeasureTheory Measure

/-- If on every open subset of an open set `C` on which `f` is continuous the measure `ν` of
the image equals the measure `μ`, then `f` pushes `μ` restricted to `C` to `ν` restricted to the
image of `C`. -/
theorem map_restrict_eq_restrict_image {X Γ : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    (μ : Measure X) (ν : Measure Γ) {f : X → Γ} {C : Set X} (hC : IsOpen C)
    (hf : ContinuousOn f C) (hfin : μ C ≠ ∞)
    (h : ∀ W ⊆ C, IsOpen W → ν (f '' W) = μ W) :
    (μ.restrict C).map f = ν.restrict (f '' C) := by
  have hm : AEMeasurable f (μ.restrict C) := hf.aemeasurable hC.measurableSet
  have : IsFiniteMeasure (μ.restrict C) := isFiniteMeasure_restrict.mpr hfin
  have himg : ∀ O : Set Γ, O ∩ f '' C = f '' (C ∩ f ⁻¹' O) := fun O => by
    ext y
    constructor
    · rintro ⟨hy, ⟨x, hx, rfl⟩⟩
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
      exact ⟨hy, ⟨x, hx, rfl⟩⟩
  refine ext_of_generate_finite {s | IsOpen s} (by rw [BorelSpace.measurable_eq (α := Γ)]; rfl)
    isPiSystem_isOpen (fun O hO => ?_) ?_
  · rw [map_apply_of_aemeasurable hm hO.measurableSet, restrict_apply' hC.measurableSet,
      restrict_apply hO.measurableSet, himg, h _ inter_subset_left
        (hf.isOpen_inter_preimage hC hO), inter_comm]
  · rw [map_apply_of_aemeasurable hm MeasurableSet.univ, preimage_univ, restrict_apply_univ,
      restrict_apply_univ, h C subset_rfl hC]

section Sum

variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
  [IsUltrametricDist Y] (𝔱 𝔮 : Submodule F Y) (hc : IsCompl 𝔱 𝔮)

/-- The sum map of a complementary pair of subspaces, as a continuous linear equivalence. -/
def sumEquiv : (𝔱 × 𝔮) ≃L[F] Y :=
  (Submodule.prodEquivOfIsCompl 𝔱 𝔮 hc).toContinuousLinearEquiv

@[simp] theorem sumEquiv_apply (p : 𝔱 × 𝔮) : sumEquiv 𝔱 𝔮 hc p = (p.1 : Y) + p.2 := rfl

/-- The projection onto `𝔱` along `𝔮`, as an endomorphism of `Y`. -/
def proj : Y →L[F] Y :=
  𝔱.subtypeL ∘L ContinuousLinearMap.fst F 𝔱 𝔮 ∘L (sumEquiv 𝔱 𝔮 hc).symm.toContinuousLinearMap

theorem proj_apply (y : Y) : proj 𝔱 𝔮 hc y = ((sumEquiv 𝔱 𝔮 hc).symm y).1 := rfl

theorem sumEquiv_symm_coe_fst (v : 𝔱) : (sumEquiv 𝔱 𝔮 hc).symm (v : Y) = (v, 0) := by
  apply (sumEquiv 𝔱 𝔮 hc).injective
  simp

theorem sumEquiv_symm_coe_snd (w : 𝔮) : (sumEquiv 𝔱 𝔮 hc).symm (w : Y) = (0, w) := by
  apply (sumEquiv 𝔱 𝔮 hc).injective
  simp

theorem proj_proj (y : Y) : proj 𝔱 𝔮 hc (proj 𝔱 𝔮 hc y) = proj 𝔱 𝔮 hc y := by
  rw [proj_apply, proj_apply, sumEquiv_symm_coe_fst]

theorem mem_of_proj_eq {y : Y} (h : proj 𝔱 𝔮 hc y = y) : y ∈ 𝔱 := by
  rw [← h, proj_apply]
  exact ((sumEquiv 𝔱 𝔮 hc).symm y).1.property

theorem mem_of_proj_eq_zero {y : Y} (h : proj 𝔱 𝔮 hc y = 0) : y ∈ 𝔮 := by
  have hy := (sumEquiv 𝔱 𝔮 hc).apply_symm_apply y
  rw [sumEquiv_apply] at hy
  rw [proj_apply] at h
  rw [← hy, h, zero_add]
  exact ((sumEquiv 𝔱 𝔮 hc).symm y).2.property

/-- The closed lattice of elements whose two components have norm at most `1`. -/
def lattice : AddSubgroup Y where
  carrier := {y | ‖(sumEquiv 𝔱 𝔮 hc).symm y‖ ≤ 1}
  add_mem' := by
    intro a b ha hb
    have key : ∀ (S : Submodule F Y) (u v : S), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u + v‖ ≤ 1 :=
      fun S u v hu hv => by
        change ‖((u : Y) + (v : Y))‖ ≤ 1
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)
    simp only [Set.mem_ofPred_eq, norm_prod_le_iff] at ha hb
    change ‖(sumEquiv 𝔱 𝔮 hc).symm (a + b)‖ ≤ 1
    rw [map_add, norm_prod_le_iff]
    exact ⟨key _ _ _ ha.1 hb.1, key _ _ _ ha.2 hb.2⟩
  zero_mem' := by simp
  neg_mem' := by
    intro y hy
    simpa using hy

theorem coe_lattice : (lattice 𝔱 𝔮 hc : Set Y) = sumEquiv 𝔱 𝔮 hc '' closedBall 0 1 := by
  ext y
  constructor
  · intro h
    exact ⟨_, mem_closedBall_zero_iff.mpr h, (sumEquiv 𝔱 𝔮 hc).apply_symm_apply y⟩
  · rintro ⟨p, hp, rfl⟩
    change ‖(sumEquiv 𝔱 𝔮 hc).symm (sumEquiv 𝔱 𝔮 hc p)‖ ≤ 1
    rwa [ContinuousLinearEquiv.symm_apply_apply, ← mem_closedBall_zero_iff]

theorem proj_mem_lattice {y : Y} (hy : y ∈ lattice 𝔱 𝔮 hc) :
    proj 𝔱 𝔮 hc y ∈ lattice 𝔱 𝔮 hc := by
  have hy' : ‖(sumEquiv 𝔱 𝔮 hc).symm y‖ ≤ 1 := hy
  change ‖(sumEquiv 𝔱 𝔮 hc).symm (proj 𝔱 𝔮 hc y)‖ ≤ 1
  rw [proj_apply, sumEquiv_symm_coe_fst, norm_prod_le_iff]
  exact ⟨(norm_prod_le_iff.mp hy').1, by simp⟩

theorem mem_scaled_iff (t : Fˣ) (y : Y) :
    y ∈ Tempered.scaledSubgroup (lattice 𝔱 𝔮 hc) t ↔
      ‖(sumEquiv 𝔱 𝔮 hc).symm y‖ ≤ ‖(t : F)‖ := by
  change ‖(sumEquiv 𝔱 𝔮 hc).symm (t⁻¹ • y)‖ ≤ 1 ↔ _
  have ht : 0 < ‖(t : F)‖ := norm_pos_iff.mpr t.ne_zero
  rw [Units.smul_def, map_smul, norm_smul, Units.val_inv_eq_inv_val, norm_inv,
    inv_mul_le_iff₀ ht, mul_one]

theorem coe_scaled (t : Fˣ) : (Tempered.scaledSubgroup (lattice 𝔱 𝔮 hc) t : Set Y) =
    sumEquiv 𝔱 𝔮 hc '' closedBall 0 ‖(t : F)‖ := by
  ext y
  rw [SetLike.mem_coe, mem_scaled_iff]
  constructor
  · intro h
    exact ⟨_, mem_closedBall_zero_iff.mpr h, (sumEquiv 𝔱 𝔮 hc).apply_symm_apply y⟩
  · rintro ⟨p, hp, rfl⟩
    rwa [ContinuousLinearEquiv.symm_apply_apply, ← mem_closedBall_zero_iff]

theorem norm_le_of_mem_scaled {t : Fˣ} {y : Y}
    (hy : y ∈ Tempered.scaledSubgroup (lattice 𝔱 𝔮 hc) t) : ‖y‖ ≤ ‖(t : F)‖ := by
  rw [mem_scaled_iff, norm_prod_le_iff] at hy
  rw [← (sumEquiv 𝔱 𝔮 hc).apply_symm_apply y, sumEquiv_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy.1 hy.2)

theorem coe_mem_scaled_fst {t : Fˣ} {v : 𝔱} (hv : ‖v‖ ≤ ‖(t : F)‖) :
    (v : Y) ∈ Tempered.scaledSubgroup (lattice 𝔱 𝔮 hc) t := by
  rw [mem_scaled_iff, sumEquiv_symm_coe_fst, norm_prod_le_iff]
  exact ⟨hv, by simp⟩

theorem coe_mem_scaled_snd {t : Fˣ} {w : 𝔮} (hw : ‖w‖ ≤ ‖(t : F)‖) :
    (w : Y) ∈ Tempered.scaledSubgroup (lattice 𝔱 𝔮 hc) t := by
  rw [mem_scaled_iff, sumEquiv_symm_coe_snd, norm_prod_le_iff]
  exact ⟨by simp, hw⟩

end Sum

section Image

variable {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] {G : Type*} [Group G]
  [TopologicalSpace G]

/-- The image of an additive subgroup under a chart which carries its additive cosets to left
cosets is a subgroup. -/
def imageSubgroup (e : OpenPartialHomeomorph Y G) (B : AddSubgroup Y) (h₀ : e 0 = 1)
    (hcoset : ∀ x ∈ B,
      (fun y => e (x + y)) '' (B : Set Y) = (fun y => e x * e y) '' (B : Set Y)) :
    Subgroup G where
  carrier := e '' (B : Set Y)
  one_mem' := ⟨0, B.zero_mem, h₀⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    have : e x * e y ∈ (fun y => e (x + y)) '' (B : Set Y) := by
      rw [hcoset x hx]
      exact ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hz'⟩ := this
    exact ⟨x + z, B.add_mem hx hz, hz'⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    have : (1 : G) ∈ (fun y => e x * e y) '' (B : Set Y) := by
      rw [← hcoset x hx]
      exact ⟨-x, B.neg_mem hx, by simp only [add_neg_cancel, h₀]⟩
    obtain ⟨z, hz, hz'⟩ := this
    exact ⟨z, hz, (eq_inv_of_mul_eq_one_right hz')⟩

/-- The image subgroup of an open additive subgroup inside the chart's source is open. -/
def imageOpenSubgroup (e : OpenPartialHomeomorph Y G) (B : AddSubgroup Y) (h₀ : e 0 = 1)
    (hcoset : ∀ x ∈ B,
      (fun y => e (x + y)) '' (B : Set Y) = (fun y => e x * e y) '' (B : Set Y))
    (hB : IsOpen (B : Set Y)) (hBs : (B : Set Y) ⊆ e.source) : OpenSubgroup G :=
  { imageSubgroup e B h₀ hcoset with isOpen' := e.isOpen_image_of_subset_source hB hBs }

theorem coe_imageOpenSubgroup (e : OpenPartialHomeomorph Y G) (B : AddSubgroup Y)
    (h₀ : e 0 = 1)
    (hcoset : ∀ x ∈ B,
      (fun y => e (x + y)) '' (B : Set Y) = (fun y => e x * e y) '' (B : Set Y))
    (hB : IsOpen (B : Set Y)) (hBs : (B : Set Y) ⊆ e.source) :
    (imageOpenSubgroup e B h₀ hcoset hB hBs : Set G) = e '' (B : Set Y) := rfl

end Image

section Chart

open QuotientIntegration _root_.Topology

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
  [ProperSpace F]
  {A : Type*} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
  [IsUltrametricDist Y] [MeasurableSpace Y] [BorelSpace Y]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **The coset chart.** Let `e` be an exponential chart of `G` on `Y = 𝔱 ⊕ 𝔮`, let `H` be a
closed subgroup whose exponential coordinates near `0` are the small elements of `𝔱`, carrying
`b` times Haar measure of `𝔱` to Haar measure of `H`, while `e` carries `a` times Haar measure of
`Y` to Haar measure of `G`. If `e` separates small elements of `𝔮` modulo `H`, then on every
small closed ball `Q` of `𝔮` the map `w ↦ H e(w)` is an open embedding into `H \ G`, and it
carries `a / b` times Haar measure of `𝔮` on `Q` to the compatible quotient measure. -/
theorem cosetChart (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (hi : Topology.IsEmbedding i) (he : 0 ∈ e.source) (h₀ : e 0 = 1)
    (hrep : ∀ x ∈ e.source, ρ (e x) = NormedSpace.exp (i x))
    (𝔱 𝔮 : Submodule F Y) (hc : IsCompl 𝔱 𝔮)
    [MeasurableSpace 𝔱] [BorelSpace 𝔱] [MeasurableSpace 𝔮] [BorelSpace 𝔮]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (dg : Measure G) [IsHaarMeasure dg]
    (dh : Measure H) [IsHaarMeasure dh] [dh.Regular] [IsMulRightInvariant dh]
    (ν : Measure (LeftQuotient H)) (hν : IsCompatible H dg dh ν)
    (dX : Measure Y) (dZ : Measure 𝔱) (dQ : Measure 𝔮) [IsAddHaarMeasure dZ]
    [IsAddHaarMeasure dQ] (hX : dX = (dZ.prod dQ).map (sumEquiv 𝔱 𝔮 hc))
    (a b : ℝ) (hb : 0 < b)
    (ha : ∃ U ∈ 𝓝 (0 : Y), U ⊆ e.source ∧
      ∀ W ⊆ U, IsOpen W → dg (e '' W) = ENNReal.ofReal a * dX W)
    (hH₀ : ∃ U ∈ 𝓝 (0 : 𝔱), ∃ f : 𝔱 → H, ContinuousOn f U ∧ (∀ v ∈ U, (f v : G) = e v) ∧
      ∀ W ⊆ U, IsOpen W → dh (f '' W) = ENNReal.ofReal b * dZ W)
    (hQ : ∃ ε > 0, ∀ w w' : 𝔮, ‖w‖ < ε → ‖w'‖ < ε → e w' * (e w)⁻¹ ∈ H → w = w') :
    ∃ R > 0, ∀ t : F, t ≠ 0 → ‖t‖ ≤ R →
      IsOpenEmbedding (fun w : closedBall (0 : 𝔮) ‖t‖ => leftQuotientMap H (e w)) ∧
      ((ENNReal.ofReal (a / b) • dQ).restrict (closedBall 0 ‖t‖)).map
          (fun w : 𝔮 => leftQuotientMap H (e w)) =
        ν.restrict ((fun w : 𝔮 => leftQuotientMap H (e w)) '' closedBall 0 ‖t‖) := by
  classical
  have := FiniteDimensional.proper F 𝔱
  have := FiniteDimensional.proper F 𝔮
  have : CompleteSpace Y := FiniteDimensional.complete F Y
  set S := sumEquiv 𝔱 𝔮 hc with hS
  -- the group law in coordinates `𝔱 × 𝔮`
  set Φ : 𝔱 × 𝔮 → Y := fun p => WeylExpChart.law e ((p.1 : Y), (p.2 : Y)) with hΦ
  obtain ⟨hlaw, hlaw_eq⟩ := WeylExpChart.hasStrictFDerivAt_law i ρ e hi he h₀ hrep
  have hinc : HasStrictFDerivAt (fun p : 𝔱 × 𝔮 => ((p.1 : Y), (p.2 : Y)))
      ((𝔱.subtypeL).prodMap (𝔮.subtypeL)) 0 :=
    ((𝔱.subtypeL).prodMap (𝔮.subtypeL)).hasStrictFDerivAt
  have hΦd : HasStrictFDerivAt Φ (S : 𝔱 × 𝔮 →L[F] Y) 0 := by
    have h := HasStrictFDerivAt.comp (x := (0 : 𝔱 × 𝔮)) hlaw hinc
    convert h using 1
    ext p <;> simp [S, WeylExpChart.plus_apply]
  obtain ⟨R₁, hR₁, hloc⟩ :=
    Langlands.Analysis.local_map_restrict_eq_of_hasStrictFDerivAt (dZ.prod dQ) S hΦd
  have hΦ0 : Φ 0 = 0 := by
    change e.symm (e 0 * e 0) = 0
    rw [h₀, mul_one, ← h₀, e.left_inv he]
  have hfacev : ∀ᶠ p in 𝓝 (0 : 𝔱 × 𝔮), e (Φ p) = e (p.1 : Y) * e (p.2 : Y) :=
    ((continuous_subtype_val.prodMap continuous_subtype_val).tendsto' (0 : 𝔱 × 𝔮)
      (0 : Y × Y) rfl).eventually hlaw_eq
  obtain ⟨δ₁, hδ₁, hfac₁⟩ := Metric.eventually_nhds_iff.mp hfacev
  -- the cosets of small lattices
  have hLo : IsOpen (lattice 𝔱 𝔮 hc : Set Y) := by
    rw [coe_lattice]
    exact S.toHomeomorph.isOpenMap _ (IsUltrametricDist.isOpen_closedBall _ one_ne_zero)
  have hLc : IsCompact (lattice 𝔱 𝔮 hc : Set Y) := by
    rw [coe_lattice]
    exact (isCompact_closedBall _ _).image S.continuous
  obtain ⟨V, hV0, -, hVprop⟩ := Tempered.exponentialFactor i ρ e (lattice 𝔱 𝔮 hc)
    (proj 𝔱 𝔮 hc) hi he h₀ hrep hLo hLc (proj_proj 𝔱 𝔮 hc)
    (fun x hx => proj_mem_lattice 𝔱 𝔮 hc hx)
  obtain ⟨U, hU0, hUsrc, hUmeas⟩ := ha
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.mem_nhds_iff.mp (inter_mem hV0 hU0)
  obtain ⟨U', hU'0, f, hfcont, hfe, hfmeas⟩ := hH₀
  obtain ⟨δ₃, hδ₃, hδ₃'⟩ := Metric.mem_nhds_iff.mp hU'0
  obtain ⟨ε, hε, hQ0⟩ := hQ
  refine ⟨min (min R₁ (δ₁ / 2)) (min (δ₂ / 2) (min (δ₃ / 2) (ε / 2))),
    lt_min (lt_min hR₁ (half_pos hδ₁)) (lt_min (half_pos hδ₂)
      (lt_min (half_pos hδ₃) (half_pos hε))), ?_⟩
  intro t ht0 htR
  set r := ‖t‖ with hr_def
  have hr : 0 < r := norm_pos_iff.mpr ht0
  have hr₁ : r ≤ R₁ := htR.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr₂ : r < δ₁ :=
    (htR.trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hδ₁)
  have hr₃ : r < δ₂ :=
    (htR.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hδ₂)
  have hr₄ : r < δ₃ := (htR.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))).trans_lt (half_lt_self hδ₃)
  have hr₅ : r < ε := (htR.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))).trans_lt (half_lt_self hε)
  set u : Fˣ := Units.mk0 t ht0 with hu
  have hur : ‖(u : F)‖ = r := rfl
  set B := Tempered.scaledSubgroup (lattice 𝔱 𝔮 hc) u with hB_def
  have hBimg : (B : Set Y) = S '' closedBall 0 r := by rw [hB_def, coe_scaled, hur]
  have hBnorm : ∀ y ∈ B, ‖y‖ ≤ r := fun y hy => hur ▸ norm_le_of_mem_scaled 𝔱 𝔮 hc hy
  have hBVU : (B : Set Y) ⊆ V ∩ U := fun y hy =>
    hδ₂' (mem_ball_zero_iff.mpr ((hBnorm y hy).trans_lt hr₃))
  have hBsrc : (B : Set Y) ⊆ e.source := fun y hy => hUsrc (hBVU hy).2
  have hBopen : IsOpen (B : Set Y) := by
    rw [hBimg]
    exact S.toHomeomorph.isOpenMap _ (IsUltrametricDist.isOpen_closedBall _ hr.ne')
  have hBcpt : IsCompact (B : Set Y) := by
    rw [hBimg]
    exact (isCompact_closedBall _ _).image S.continuous
  have hBmeas : MeasurableSet (B : Set Y) := hBopen.measurableSet
  have hcoset : ∀ x ∈ B,
      (fun y => e (x + y)) '' (B : Set Y) = (fun y => e x * e y) '' (B : Set Y) :=
    fun x hx => (((hVprop u (fun y hy => (hBVU hy).1)).1 x (hBVU hx).1).2)
  -- the compact open subgroup `K = e(B)`
  set K := imageOpenSubgroup e B h₀ hcoset hBopen hBsrc with hK_def
  have hKset : (K : Set G) = e '' (B : Set Y) := rfl
  have hKcpt : IsCompact (K : Set G) := hBcpt.image_of_continuousOn (e.continuousOn.mono hBsrc)
  -- the balls of `𝔱`, `𝔮` and `𝔱 × 𝔮`
  set Bt : Set 𝔱 := closedBall 0 r with hBt
  set Q : Set 𝔮 := closedBall 0 r with hQ_def
  have hcB : closedBall (0 : 𝔱 × 𝔮) r = Bt ×ˢ Q := (closedBall_prod_same _ _ _).symm
  have hBtB : ∀ v ∈ Bt, (v : Y) ∈ B := fun v hv =>
    coe_mem_scaled_fst 𝔱 𝔮 hc (hur.symm ▸ mem_closedBall_zero_iff.mp hv)
  have hQB : ∀ w ∈ Q, (w : Y) ∈ B := fun w hw =>
    coe_mem_scaled_snd 𝔱 𝔮 hc (hur.symm ▸ mem_closedBall_zero_iff.mp hw)
  have hBtU' : Bt ⊆ U' := fun v hv =>
    hδ₃' (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hv).trans_lt hr₄))
  have hQε : ∀ w ∈ Q, ‖w‖ < ε := fun w hw => (mem_closedBall_zero_iff.mp hw).trans_lt hr₅
  have hBtopen : IsOpen Bt := IsUltrametricDist.isOpen_closedBall _ hr.ne'
  have hQopen : IsOpen Q := IsUltrametricDist.isOpen_closedBall _ hr.ne'
  obtain ⟨hbij, hmeas⟩ := hloc r ⟨hr, hr₁⟩
  rw [hΦ0, map_zero, ← hBimg] at hbij
  rw [hbij.image_eq, ← hX] at hmeas
  have hfac : ∀ p ∈ closedBall (0 : 𝔱 × 𝔮) r, e (Φ p) = e (p.1 : Y) * e (p.2 : Y) :=
    fun p hp => hfac₁ ((mem_closedBall.mp hp).trans_lt hr₂)
  have hpc : ∀ p ∈ closedBall (0 : 𝔱 × 𝔮) r, p.1 ∈ Bt ∧ p.2 ∈ Q := fun p hp => by
    rw [hcB] at hp
    exact hp
  have hcBmeas : MeasurableSet (closedBall (0 : 𝔱 × 𝔮) r) := measurableSet_closedBall
  -- the subgroup `A = H ∩ K` is the image of the ball of `𝔱`
  set A := K.comap H.subtype continuous_subtype_val with hA_def
  have hA : (A : Set H) = f '' Bt := by
    ext h
    constructor
    · intro hh
      obtain ⟨y, hy, hyh⟩ : (h : G) ∈ e '' (B : Set Y) := hh
      obtain ⟨p, hp, rfl⟩ := hbij.surjOn hy
      have hp' := hpc p hp
      have hfp := hfe p.1 (hBtU' hp'.1)
      have hp2 : e (p.2 : Y) = (f p.1 : G)⁻¹ * h := by
        rw [hfp, ← hyh, hfac p hp, inv_mul_cancel_left]
      have hmem : e (p.2 : Y) * (e ((0 : 𝔮) : Y))⁻¹ ∈ H := by
        rw [Submodule.coe_zero, h₀, inv_one, mul_one, hp2]
        exact H.mul_mem (H.inv_mem (f p.1).2) h.2
      have h20 := hQ0 0 p.2 (by rw [norm_zero]; exact hε) (hQε p.2 hp'.2) hmem
      refine ⟨p.1, hp'.1, Subtype.ext ?_⟩
      rw [hfp, ← hyh, hfac p hp, ← h20, Submodule.coe_zero, h₀, mul_one]
    · rintro ⟨v, hv, rfl⟩
      show ((f v : H) : G) ∈ e '' (B : Set Y)
      exact ⟨(v : Y), hBtB v hv, (hfe v (hBtU' hv)).symm⟩
  have hAcpt : IsCompact (A : Set H) := by
    rw [hA]
    exact (isCompact_closedBall _ _).image_of_continuousOn (hfcont.mono hBtU')
  have : CompactSpace A := isCompact_iff_compactSpace.mp hAcpt
  have : CompactSpace Q := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  -- the product map `A × Q → K`
  let s : Q → K := fun w => ⟨e ((w : 𝔮) : Y),
    show e ((w : 𝔮) : Y) ∈ e '' (B : Set Y) from ⟨_, hQB _ w.2, rfl⟩⟩
  let m₀ : A × Q → K := fun p =>
    ⟨((p.1 : H) : G) * e ((p.2 : 𝔮) : Y), K.mul_mem p.1.2 (s p.2).2⟩
  have hm₀inj : Function.Injective m₀ := by
    rintro ⟨a₁, w₁⟩ ⟨a₂, w₂⟩ h12
    have h12' : ((a₁ : H) : G) * e ((w₁ : 𝔮) : Y) = ((a₂ : H) : G) * e ((w₂ : 𝔮) : Y) :=
      congrArg Subtype.val h12
    have hmem : e ((w₂ : 𝔮) : Y) * (e ((w₁ : 𝔮) : Y))⁻¹ ∈ H := by
      have : e ((w₂ : 𝔮) : Y) * (e ((w₁ : 𝔮) : Y))⁻¹ = ((a₂ : H) : G)⁻¹ * ((a₁ : H) : G) := by
        rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul, h12']
      rw [this]
      exact H.mul_mem (H.inv_mem (a₂ : H).2) (a₁ : H).2
    have hw : w₁ = w₂ := Subtype.ext (hQ0 _ _ (hQε _ w₁.2) (hQε _ w₂.2) hmem)
    subst hw
    have ha : a₁ = a₂ := Subtype.ext (Subtype.ext (mul_right_cancel h12'))
    rw [ha]
  have hm₀surj : Function.Surjective m₀ := by
    rintro ⟨k, hk⟩
    obtain ⟨y, hy, rfl⟩ : k ∈ e '' (B : Set Y) := hk
    obtain ⟨p, hp, rfl⟩ := hbij.surjOn hy
    have hp' := hpc p hp
    have hfA : f p.1 ∈ A := by
      show ((f p.1 : H) : G) ∈ e '' (B : Set Y)
      exact ⟨(p.1 : Y), hBtB _ hp'.1, (hfe _ (hBtU' hp'.1)).symm⟩
    refine ⟨(⟨f p.1, hfA⟩, ⟨p.2, hp'.2⟩), Subtype.ext ?_⟩
    show ((f p.1 : H) : G) * e ((p.2 : 𝔮) : Y) = e (Φ p)
    rw [hfe _ (hBtU' hp'.1), hfac p hp]
  have hm₀cont : Continuous m₀ := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).mul ?_
    refine e.continuousOn.comp_continuous
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)) ?_
    exact fun p => hBsrc (hQB _ p.2.2)
  let m : A × Q ≃ₜ K :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective m₀ ⟨hm₀inj, hm₀surj⟩) hm₀cont
  have hm : ∀ p : A × Q, (m p : G) = (p.1.val : G) * (s p.2 : G) := fun p => rfl
  -- the measures
  set κ := ENNReal.ofReal (a / b) with hκ
  set μX : Measure Q := (κ • dQ).comap Subtype.val with hμX
  have hQmeas : MeasurableSet Q := hQopen.measurableSet
  have hμXmap : μX.map Subtype.val = (κ • dQ).restrict Q := map_comap_subtype_coe hQmeas _
  have : IsFiniteMeasure μX := by
    constructor
    have h1 : μX univ = ((κ • dQ).restrict Q) univ := by
      rw [← hμXmap, Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
    rw [h1, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall _ _).measure_lt_top
  set eb : Y → G := (B : Set Y).piecewise e (fun _ => 1) with heb
  have hebm : Measurable eb :=
    (e.continuousOn.mono hBsrc).measurable_piecewise continuousOn_const hBmeas
  have hebB : ∀ y ∈ (B : Set Y), eb y = e y := fun y hy => piecewise_eq_of_mem _ _ _ hy
  set fb : 𝔱 → H := Bt.piecewise f (fun _ => 1) with hfb
  have hfbm : Measurable fb :=
    (hfcont.mono hBtU').measurable_piecewise continuousOn_const hBtopen.measurableSet
  have hfbB : ∀ v ∈ Bt, fb v = f v := fun v hv => piecewise_eq_of_mem _ _ _ hv
  set J : H × 𝔮 → G := fun q => ((q.1 : H) : G) * eb ((q.2 : 𝔮) : Y) with hJ
  have hJm : Measurable J :=
    (continuous_subtype_val.measurable.comp measurable_fst).mul
      (hebm.comp (continuous_subtype_val.measurable.comp measurable_snd))
  have hdh : ((ENNReal.ofReal b • dZ).restrict Bt).map fb = dh.restrict (A : Set H) := by
    rw [hA, ← image_congr hfbB]
    refine map_restrict_eq_restrict_image _ _ hBtopen ((hfcont.mono hBtU').congr hfbB) ?_ ?_
    · rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
    · intro W hW hWo
      rw [image_congr (fun v hv => hfbB v (hW hv)), hfmeas W (hW.trans hBtU') hWo,
        Measure.smul_apply, smul_eq_mul]
  have : IsAddHaarMeasure dX := by rw [hX]; infer_instance
  have hdg : ((ENNReal.ofReal a • dX).restrict B).map eb = dg.restrict (K : Set G) := by
    rw [hKset, ← image_congr hebB]
    refine map_restrict_eq_restrict_image _ _ hBopen ((e.continuousOn.mono hBsrc).congr hebB)
      ?_ ?_
    · rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBcpt.measure_lt_top.ne
    · intro W hW hWo
      rw [image_congr (fun y hy => hebB y (hW hy)),
        hUmeas W (hW.trans fun y hy => (hBVU hy).2) hWo, Measure.smul_apply, smul_eq_mul]
  have hprodμ : ((ENNReal.ofReal b • dZ).restrict Bt).prod ((κ • dQ).restrict Q) =
      (ENNReal.ofReal a • (dZ.prod dQ)).restrict (closedBall 0 r) := by
    rw [restrict_smul, restrict_smul, prod_smul_left, prod_smul_right, prod_restrict, smul_smul,
      ← hcB, restrict_smul]
    congr 1
    rw [hκ, ← ENNReal.ofReal_mul hb.le]
    congr 1
    field_simp
  have hΦcont : ContinuousOn Φ (closedBall 0 r) := by
    have h1 : ContinuousOn (fun p : 𝔱 × 𝔮 => e (p.1 : Y) * e (p.2 : Y)) (closedBall 0 r) := by
      refine ContinuousOn.mul ?_ ?_
      · exact e.continuousOn.comp (continuous_subtype_val.comp continuous_fst).continuousOn
          fun p hp => hBsrc (hBtB _ (hpc p hp).1)
      · exact e.continuousOn.comp (continuous_subtype_val.comp continuous_snd).continuousOn
          fun p hp => hBsrc (hQB _ (hpc p hp).2)
    show ContinuousOn (e.symm ∘ fun p : 𝔱 × 𝔮 => e (p.1 : Y) * e (p.2 : Y)) _
    refine e.continuousOn_symm.comp h1 fun p hp => ?_
    show e (p.1 : Y) * e (p.2 : Y) ∈ e.target
    rw [← hfac p hp]
    exact e.map_source (hBsrc (hbij.mapsTo hp))
  have hΦae : AEMeasurable Φ ((dZ.prod dQ).restrict (closedBall 0 r)) :=
    hΦcont.aemeasurable hcBmeas
  have hAemb : MeasurableEmbedding (A.subtype : A → H) :=
    MeasurableEmbedding.subtype_coe A.isOpen.measurableSet
  have hrange : Set.range (A.subtype : A → H) = (A : Set H) := Subtype.range_coe
  have hfun : (fun p : A × Q => (m p : G)) = J ∘ Prod.map A.subtype Subtype.val := by
    funext p
    show ((p.1 : H) : G) * e ((p.2 : 𝔮) : Y) = ((A.subtype p.1 : H) : G) * eb ((p.2 : 𝔮) : Y)
    rw [hebB _ (hQB _ p.2.2)]
    rfl
  have hprod : ((dh.comap A.subtype).prod μX).map (fun p => (m p : G)) =
      dg.restrict (K : Set G) := by
    calc ((dh.comap A.subtype).prod μX).map (fun p => (m p : G))
        = ((dh.comap A.subtype).prod μX).map (J ∘ Prod.map A.subtype Subtype.val) := by
          rw [hfun]
      _ = ((dh.restrict (A : Set H)).prod ((κ • dQ).restrict Q)).map J := by
          rw [← Measure.map_map hJm (hAemb.measurable.prodMap measurable_subtype_coe),
            ← Measure.map_prod_map _ _ hAemb.measurable measurable_subtype_coe,
            hAemb.map_comap, hrange, hμXmap]
      _ = (((ENNReal.ofReal b • dZ).restrict Bt).prod ((κ • dQ).restrict Q)).map
            (J ∘ Prod.map fb id) := by
          rw [← hdh, ← Measure.map_map hJm (hfbm.prodMap measurable_id),
            ← Measure.map_prod_map _ _ hfbm measurable_id, Measure.map_id]
      _ = (ENNReal.ofReal a • (dZ.prod dQ).restrict (closedBall 0 r)).map (eb ∘ Φ) := by
          rw [hprodμ, restrict_smul]
          refine Measure.map_congr (ae_smul_measure (ae_restrict_of_forall_mem hcBmeas
            fun p hp => ?_) _)
          have hp' := hpc p hp
          show ((fb p.1 : H) : G) * eb ((p.2 : 𝔮) : Y) = eb (Φ p)
          rw [hfbB _ hp'.1, hebB _ (hQB _ hp'.2), hebB _ (hbij.mapsTo hp), hfac p hp,
            hfe _ (hBtU' hp'.1)]
      _ = ((ENNReal.ofReal a • dX).restrict B).map eb := by
          rw [restrict_smul, ← hmeas, ← Measure.map_smul _ hΦae,
            AEMeasurable.map_map_of_aemeasurable hebm.aemeasurable (hΦae.smul_measure _)]
      _ = dg.restrict (K : Set G) := hdg
  -- the quotient chart
  have hchart := compactOpenQuotientChart H hH dg dh ν hν K hKcpt μX s m hm hprod
  refine ⟨hchart.1, ?_⟩
  have hcQ : ContinuousOn (fun w : 𝔮 => leftQuotientMap H (e w)) Q :=
    (leftQuotient_isOpenQuotientMap H).continuous.comp_continuousOn
      (e.continuousOn.comp continuous_subtype_val.continuousOn fun w hw => hBsrc (hQB w hw))
  have hcQae : AEMeasurable (fun w : 𝔮 => leftQuotientMap H (e w)) (μX.map Subtype.val) := by
    rw [hμXmap]
    exact hcQ.aemeasurable hQmeas
  rw [← hμXmap, AEMeasurable.map_map_of_aemeasurable hcQae measurable_subtype_coe.aemeasurable,
    image_eq_range]
  exact hchart.2.2

end Chart

end Langlands.Endoscopy.LieKernel.WeylCosetChart
