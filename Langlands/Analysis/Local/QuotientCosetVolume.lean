import Langlands.Analysis.Local.QuotientMeasure
import Mathlib.Topology.LocallyConstant.Algebra

/-! # Volumes of images of compact open cosets in `H \ G`

Let `ν` be a quotient measure on `H \ G` compatible with measures `μG` on `G` and `μH` on `H`
(the Weil integral formula `QuotientIntegration.IsCompatible`). For a compact open subgroup `K`
of `G` and `x ∈ G`, the image `S` of the coset `x K` in `H \ G` satisfies
`μH(H ∩ x K x⁻¹) · ν(S) = μG(x K)`. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Langlands.QuotientIntegration

universe uG

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
  (μG : Measure G) (μH : Measure H) [IsMulRightInvariant μH]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]

/-- The points of `G` lying in the coset `x K`. -/
def cosetSet (K : Subgroup G) (x : G) : Set G := {g | x⁻¹ * g ∈ K}

/-- The elements of `H` lying in `x K x⁻¹`. -/
def conjugateIntersection (K : Subgroup G) (x : G) : Set H := {h | x⁻¹ * (h : G) * x ∈ K}

/-- The image of the coset `x K` in `H \ G`. -/
def cosetImage (K : Subgroup G) (x : G) : Set (LeftQuotient H) :=
  Quotient.mk _ '' cosetSet K x

variable {H}

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace H] [BorelSpace H] [MeasurableMul H] [MeasurableSpace (LeftQuotient H)]
  [BorelSpace (LeftQuotient H)] in
theorem mem_cosetImage_iff (K : Subgroup G) (x g : G) :
    (Quotient.mk _ g : LeftQuotient H) ∈ cosetImage H K x ↔
      ∃ h : H, x⁻¹ * ((h : G) * g) ∈ K := by
  constructor
  · rintro ⟨y, hy, hyg⟩
    have hrel : QuotientGroup.rightRel H y g := Quotient.exact hyg
    rw [QuotientGroup.rightRel_apply] at hrel
    refine ⟨⟨(g * y⁻¹)⁻¹, H.inv_mem hrel⟩, ?_⟩
    have hy' : (g * y⁻¹)⁻¹ * g = y := by group
    show x⁻¹ * ((g * y⁻¹)⁻¹ * g) ∈ K
    rw [hy']
    exact hy
  · rintro ⟨h, hh⟩
    refine ⟨(h : G) * g, hh, ?_⟩
    refine Quotient.sound ((QuotientGroup.rightRel_apply).2 ?_)
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    exact H.inv_mem h.property

variable (H)

omit [MeasurableSpace G] [BorelSpace G] in
theorem isOpen_cosetSet {K : Subgroup G} (hK : IsOpen (K : Set G)) (x : G) :
    IsOpen (cosetSet K x) :=
  hK.preimage (continuous_const.mul continuous_id)

omit [MeasurableSpace G] [BorelSpace G] in
theorem isClosed_cosetSet {K : Subgroup G} (hK : IsClosed (K : Set G)) (x : G) :
    IsClosed (cosetSet K x) :=
  hK.preimage (continuous_const.mul continuous_id)

omit [MeasurableSpace G] [BorelSpace G] in
theorem isCompact_cosetSet {K : Subgroup G} (hK : IsCompact (K : Set G)) (x : G) :
    IsCompact (cosetSet K x) := by
  have h : cosetSet K x = (fun k => x * k) '' (K : Set G) := by
    ext g
    simp only [cosetSet, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
    constructor
    · intro hg
      exact ⟨x⁻¹ * g, hg, by group⟩
    · rintro ⟨k, hk, rfl⟩
      simpa only [inv_mul_cancel_left] using hk
  rw [h]
  exact hK.image (continuous_const.mul continuous_id)

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)] in
theorem isOpen_cosetImage {K : Subgroup G} (hK : IsOpen (K : Set G)) (x : G) :
    IsOpen (cosetImage H K x) :=
  (leftQuotient_isOpenQuotientMap H).isOpenMap _ (isOpen_cosetSet hK x)

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (LeftQuotient H)]
  [BorelSpace (LeftQuotient H)] in
/-- The orbit average of the indicator of `x K` is the indicator of its image in `H \ G`, with
value `μH(H ∩ x K x⁻¹)`. -/
theorem quotientAverage_indicator_cosetSet {K : Subgroup G} (hK : IsOpen (K : Set G)) (x : G) :
    quotientAverage H μH ((cosetSet K x).indicator fun _ => (1 : ℂ)) =
      (cosetImage H K x).indicator (fun _ => ((μH.real (conjugateIntersection H K x) : ℝ) : ℂ)) := by
  funext q
  induction q using Quotient.inductionOn with
  | h g =>
    rw [quotientAverage_mk]
    have hfun : (fun h : H => ((cosetSet K x).indicator fun _ => (1 : ℂ)) ((h : G) * g)) =
        fun h => {h : H | x⁻¹ * ((h : G) * g) ∈ K}.indicator (fun _ => (1 : ℂ)) h := by
      funext h
      rfl
    have hmeas : MeasurableSet {h : H | x⁻¹ * ((h : G) * g) ∈ K} :=
      (hK.preimage (continuous_const.mul (continuous_subtype_val.mul continuous_const))).measurableSet
    rw [hfun, integral_indicator_const (1 : ℂ) hmeas]
    by_cases hq : (Quotient.mk _ g : LeftQuotient H) ∈ cosetImage H K x
    · rw [Set.indicator_of_mem hq]
      obtain ⟨h₀, hh₀⟩ := (mem_cosetImage_iff K x g).1 hq
      have hset : {h : H | x⁻¹ * ((h : G) * g) ∈ K} =
          (fun h : H => h * h₀⁻¹) ⁻¹' conjugateIntersection H K x := by
        ext h
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, conjugateIntersection, Subgroup.coe_mul,
          Subgroup.coe_inv]
        constructor
        · intro hh
          have := K.mul_mem hh (K.inv_mem hh₀)
          convert this using 1
          group
        · intro hh
          have := K.mul_mem hh hh₀
          convert this using 1
          group
      rw [hset, measureReal_def, measureReal_def, measure_preimage_mul_right]
      simp
    · rw [Set.indicator_of_notMem hq]
      have hempty : {h : H | x⁻¹ * ((h : G) * g) ∈ K} = ∅ := by
        ext h
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hh
        exact hq ((mem_cosetImage_iff K x g).2 ⟨h, hh⟩)
      rw [hempty]
      simp

/-- **Volume of the image of a compact open coset.** For a compatible quotient measure `ν` on
`H \ G`, a compact open subgroup `K` of `G` and `x ∈ G`, the image `S` of `x K` in `H \ G`
satisfies `μH(H ∩ x K x⁻¹) · ν(S) = μG(x K)`. -/
theorem measureReal_conjugateIntersection_mul_cosetImage {ν : Measure (LeftQuotient H)}
    (hν : IsCompatible H μG μH ν) {K : Subgroup G} (hKo : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) (x : G) :
    μH.real (conjugateIntersection H K x) * ν.real (cosetImage H K x) =
      μG.real (cosetSet K x) := by
  have hclosed : IsClosed (K : Set G) := K.isClosed_of_isOpen hKo
  have hclopen : IsClopen (cosetSet K x) :=
    ⟨isClosed_cosetSet hclosed x, isOpen_cosetSet hKo x⟩
  have hcont : Continuous ((cosetSet K x).indicator fun _ => (1 : ℂ)) := by
    have h1 : ((cosetSet K x).indicator fun _ => (1 : ℂ)) = (cosetSet K x).indicator 1 := rfl
    rw [h1, ← LocallyConstant.coe_charFn ℂ hclopen]
    exact (LocallyConstant.charFn ℂ hclopen).continuous
  have hsupp : HasCompactSupport ((cosetSet K x).indicator fun _ => (1 : ℂ)) :=
    HasCompactSupport.intro (isCompact_cosetSet hKc x) fun g hg =>
      Set.indicator_of_notMem hg _
  have h := hν.integral_formula _ hcont hsupp
  rw [quotientAverage_indicator_cosetSet H μH hKo x,
    integral_indicator_const _ (isOpen_cosetImage H hKo x).measurableSet,
    integral_indicator_const (1 : ℂ) ((isOpen_cosetSet hKo x).measurableSet),
    Complex.real_smul, Complex.real_smul, mul_one, ← Complex.ofReal_mul, Complex.ofReal_inj] at h
  rw [mul_comm]
  exact h

/-- Volumes of images of compact open cosets in `H \ G`. Let `G` be a topological group with a
measure `μG`, `H` a subgroup with a right-invariant measure `μH`, `K` a compact open subgroup of
`G` and `x ∈ G`.

1. the orbit average `H g ↦ ∫_H 1_{x K}(h g) dμH(h)` of the indicator of `x K` is
   `μH(H ∩ x K x⁻¹)` on the image of `x K` in `H \ G` and `0` elsewhere;
2. for every quotient measure `ν` on `H \ G` compatible with `μG` and `μH`,
   `μH(H ∩ x K x⁻¹) · ν(image of x K) = μG(x K)` (as real numbers). -/
def QuotientCosetVolumeStatement : Prop :=
  (∀ (G : Type uG) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
      (μH : Measure H) [IsMulRightInvariant μH] (K : Subgroup G), IsOpen (K : Set G) →
      ∀ x : G, quotientAverage H μH ((cosetSet K x).indicator fun _ => (1 : ℂ)) =
        (cosetImage H K x).indicator
          (fun _ => ((μH.real (conjugateIntersection H K x) : ℝ) : ℂ))) ∧
  (∀ (G : Type uG) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MeasurableSpace G] [BorelSpace G]
      (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
      (μG : Measure G) (μH : Measure H) [IsMulRightInvariant μH]
      [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
      (ν : Measure (LeftQuotient H)), IsCompatible H μG μH ν →
      ∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) → ∀ x : G,
      μH.real (conjugateIntersection H K x) * ν.real (cosetImage H K x) =
        μG.real (cosetSet K x))

theorem quotientCosetVolume : QuotientCosetVolumeStatement.{uG} := by
  refine ⟨?_, ?_⟩
  · intro G _ _ _ H _ _ _ μH _ K hK x
    exact quotientAverage_indicator_cosetSet H μH hK x
  · intro G _ _ _ _ _ H _ _ _ μG μH _ _ _ ν hν K hKo hKc x
    exact measureReal_conjugateIntersection_mul_cosetImage H μG μH hν hKo hKc x

end Langlands.QuotientIntegration
