import Langlands.Geometry.Manifold.LinearLieGroup.HaarPullback
import Langlands.Representation.Archimedean.CoverCompactLieGroup
import Langlands.Representation.Archimedean.CoverCompactProductCoordinates
import Langlands.Representation.Archimedean.FiniteCoverTopology

/-! # Haar measure in lifted compact product coordinates -/

set_option autoImplicit false

noncomputable section

open Filter Function MeasureTheory Metric Multiplicative Set Topology
open scoped ENNReal

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

private theorem map_image_le_card_ker_mul {K L : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] [Group L] [MeasurableSpace L]
    (q : K →* L) (hq : Measurable q) [Fintype q.ker]
    (μ : Measure K) [μ.IsMulLeftInvariant] {A : Set K} (hA : MeasurableSet (q '' A)) :
    μ.map q (q '' A) ≤ (Fintype.card q.ker : ℝ≥0∞) * μ A := by
  have hpre : q ⁻¹' (q '' A) ⊆ ⋃ z : q.ker, (fun x : K => (z : K) * x) ⁻¹' A := by
    rintro x ⟨y, hy, he⟩
    have hz : y * x⁻¹ ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
    exact mem_iUnion.mpr ⟨⟨y * x⁻¹, hz⟩, by simpa [mul_assoc] using hy⟩
  rw [Measure.map_apply hq hA]
  calc
    _ ≤ μ (⋃ z : q.ker, (fun x : K => (z : K) * x) ⁻¹' A) := measure_mono hpre
    _ ≤ ∑' z : q.ker, μ ((fun x : K => (z : K) * x) ⁻¹' A) := measure_iUnion_le _
    _ = _ := by simp [measure_preimage_mul]

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  [MeasurableSpace (R.coverMaximalCompact p)] [BorelSpace (R.coverMaximalCompact p)]

local notation "K" => R.coverMaximalCompact p
local notation "L" => R.compactToUnits.range

/-- Lebesgue measure on the closed coordinate ball, pushed forward by the
lifted product of compact one-parameter subgroups. -/
noncomputable def RealReductiveGroup.coverCompactProductVolume {d : ℕ}
    (b : Module.Basis (Fin d) ℝ R.realKAlgebra) (r : ℝ) : Measure K :=
  (volume.restrict (closedBall 0 r)).map (R.coverCompactOneParameterProduct p b)

/-- In a small closed ball of lifted product coordinates, the pushforward of
Lebesgue measure is dominated by a finite multiple of compact Haar measure. -/
theorem RealReductiveGroup.exists_coverCompactProductVolume_le (hp : IsFiniteCentralCover p)
    {d : ℕ} (b : Module.Basis (Fin d) ℝ R.realKAlgebra) (μ : Measure K) [μ.IsHaarMeasure] :
    ∃ r > 0, ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      R.coverCompactProductVolume p b r ≤ c • μ := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let q := R.coverCompactToUnits p
  have hq := R.isLocalHomeomorph_coverCompactToUnits p hp
  have hqs : Surjective q :=
    R.compactToUnits.rangeRestrict_surjective.comp (hp.subgroupCover R.maximalCompact).surjective
  have hqf : (q.ker : Set K).Finite := by
    refine (hp.subgroupCover R.maximalCompact).finite_ker.subset ?_
    intro x hx
    change q x = 1 at hx
    change subgroupCover p R.maximalCompact x = 1
    apply R.isClosedEmbedding_compactToUnits.injective
    have he := congrArg (fun z : L => (z : 𝔸ˣ)) hx
    change R.compactToUnits (subgroupCover p R.maximalCompact x) = 1 at he
    simpa only [map_one] using he
  let : Fintype q.ker := hqf.fintype
  let ν := μ.map q
  let : ν.IsHaarMeasure := Measure.isHaarMeasure_map_of_isFiniteMeasure μ q hq.continuous hqs
  let h : IsExpLieAlgebra L R.compactLieAlgebra :=
    isExpLieAlgebra_of_isClosed _ R.isClosed_compactToUnits_range
  let b' := b.map R.compactLieAlgebraLinearEquiv
  let P := R.coverCompactOneParameterProduct p b
  let P₀ := h.prodExp (⇑b')
  have hP : Continuous P := by
    change Continuous (fun t : Fin d → ℝ =>
      (List.ofFn fun i => R.compactOneParameter p (b i) (ofAdd (t i))).prod)
    simpa only [List.finRange, List.map_ofFn, comp_def] using
      (continuous_list_prod (f := fun i (t : Fin d → ℝ) =>
        R.compactOneParameter p (b i) (ofAdd (t i))) (List.finRange d) fun i _ =>
          (R.continuous_compactOneParameter p hp (b i)).comp
            (continuous_ofAdd.comp (continuous_apply i)))
  have hproj (t : Fin d → ℝ) : q (P t) = P₀ t := by
    let e := (Units.coeHom 𝔸).comp R.compactToUnits.range.subtype
    apply Subtype.ext
    apply Units.ext
    change e (q (P t)) = ((h.prodExp (⇑b') t : 𝔸ˣ) : 𝔸)
    rw [IsExpLieAlgebra.val_prodExp]
    change (e.comp q) (List.ofFn fun i => R.compactOneParameter p (b i) (ofAdd (t i))).prod =
      prodExpVal (fun i => (b' i : 𝔸)) t
    rw [map_list_prod, List.map_ofFn]
    unfold prodExpVal
    congr 1
    apply congrArg List.ofFn
    funext i
    change ((R.toUnits (p (R.compactOneParameter p (b i) (ofAdd (t i)) : E))) : 𝔸) = _
    rw [R.coe_compactOneParameter p hp, R.coverOneParameter_apply p hp, R.project_coverExp p hp,
      R.coe_toUnits_exp]
    rfl
  obtain ⟨U, hU, hEmb⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.mp hq (1 : K)
  have hP₀ : P 0 = 1 := R.coverCompactOneParameterProduct_zero p b
  have hPU : ∀ᶠ t : Fin d → ℝ in 𝓝 0, P t ∈ U :=
    hP.continuousAt.eventually_mem
      (show U ∈ 𝓝 (P 0) by rwa [hP₀])
  obtain ⟨r₀, ρ, coord, _, hr₀, hρ, hρpos, _, hleft, _, _, _, hden⟩ :=
    h.exists_isChartDensity_prodExp ν b'
  let a := ρ 0 / 2
  have ha : 0 < a := half_pos (hρpos 0 (mem_ball_self hr₀))
  have hρa : ∀ᶠ t : Fin d → ℝ in 𝓝 0, a < ρ t :=
    hρ.continuousAt.eventually (lt_mem_nhds (half_lt_self (hρpos 0 (mem_ball_self hr₀))))
  obtain ⟨r₁, hr₁, hr₁good⟩ := Metric.mem_nhds_iff.mp
    (hPU.and (hρa.and (Metric.ball_mem_nhds (0 : Fin d → ℝ) hr₀)))
  let r := r₁ / 2
  let C := (ENNReal.ofReal a)⁻¹
  have ha₀ : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hC : C ≠ ⊤ := ENNReal.inv_ne_top.mpr ha₀
  refine ⟨r, half_pos hr₁, C * (Fintype.card q.ker : ℝ≥0∞),
    ENNReal.mul_ne_top hC (by simp), Measure.le_iff.mpr fun A hA => ?_⟩
  rw [RealReductiveGroup.coverCompactProductVolume, Measure.map_apply hP.measurable hA,
    Measure.restrict_apply (hP.measurable hA),
    Measure.smul_apply, smul_eq_mul]
  let S := P ⁻¹' A ∩ closedBall 0 r
  have hS : MeasurableSet S := (hP.measurable hA).inter measurableSet_closedBall
  have hgood (t : Fin d → ℝ) (ht : t ∈ S) : P t ∈ U ∧ a < ρ t ∧ t ∈ ball 0 r₀ :=
    hr₁good ((closedBall_subset_ball (half_lt_self hr₁)) ht.2)
  have hS₀ : S ⊆ ball 0 r₀ := fun t ht => (hgood t ht).2.2
  have hSinj : InjOn P₀ S := fun s hs t ht he =>
    ((hleft s (hS₀ hs)).2.symm.trans (congrArg coord he)).trans (hleft t (hS₀ ht)).2
  have himg : (U.domRestrict q) '' (Subtype.val ⁻¹' A) = q '' (A ∩ U) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, ⟨hx, x.property⟩, rfl⟩
    · rintro ⟨x, ⟨hxA, hxU⟩, rfl⟩
      exact ⟨⟨x, hxU⟩, hxA, rfl⟩
  have hB : MeasurableSet (q '' (A ∩ U)) := by
    rw [← himg]
    exact hEmb.measurableEmbedding.measurableSet_image' (measurable_subtype_coe hA)
  have hsub : P₀ '' S ⊆ q '' (A ∩ U) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨P t, ⟨ht.1, (hgood t ht).1⟩, hproj t⟩
  have hlow : ENNReal.ofReal a * volume S ≤ ν (P₀ '' S) := by
    rw [hden S hS₀ hS hSinj, ← Measure.restrict_apply_univ, ← lintegral_const]
    exact setLIntegral_mono' hS fun t ht => ENNReal.ofReal_le_ofReal (hgood t ht).2.1.le
  calc
    volume S = C * (ENNReal.ofReal a * volume S) := by
      rw [show C = (ENNReal.ofReal a)⁻¹ from rfl,
        ENNReal.inv_mul_cancel_left ha₀ ENNReal.ofReal_ne_top]
    _ ≤ C * ν (P₀ '' S) := by gcongr
    _ ≤ C * ν (q '' (A ∩ U)) := by gcongr
    _ ≤ C * ((Fintype.card q.ker : ℝ≥0∞) * μ (A ∩ U)) := by
      gcongr
      exact map_image_le_card_ker_mul q hq.continuous.measurable μ hB
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr
      exact inter_subset_left

end Langlands.RealReductive
