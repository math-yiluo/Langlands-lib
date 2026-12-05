import Langlands.Analysis.VerticalLineShiftSimplePoles

/-! # Moving a vertical segment of integration across finitely many simple poles -/

noncomputable section

open Complex MeasureTheory Set
open scoped Interval

set_option autoImplicit false

namespace Langlands.Analysis

/-- The integral of `f` along the upward vertical segment with real part `c` and imaginary
parts in `[lo, hi]`, in the variable `t` of `c + t i`. -/
def verticalSegmentIntegral (f : ℂ → ℂ) (c lo hi : ℝ) : ℂ :=
  ∫ t : ℝ in lo..hi, f (c + t * I)

/-- The integral of `f` along the horizontal segment at height `h` from real part `b` to real
part `a`, in the variable `x` of `x + h i`. -/
def horizontalSegmentIntegral (f : ℂ → ℂ) (b a h : ℝ) : ℂ :=
  ∫ x : ℝ in b..a, f (x + h * I)

/-- The coefficient `g (q h) / ∏_{h' ∈ P, h' ≠ h} (q h - q h')` attached to the index `h`.
For `h ∈ P`, `q` injective on `P` and `g` holomorphic near `q h`, it is the residue of
`g / ∏_{h ∈ P} (s - q h)` at `q h`; the singularity there is a simple pole when `g (q h) ≠ 0`
and removable when `g (q h) = 0`. Without these conditions it is only the displayed quotient. -/
def indexedPoleCoefficient {ι : Type*} [DecidableEq ι] (g : ℂ → ℂ) (P : Finset ι)
    (q : ι → ℂ) (h : ι) : ℂ :=
  g (q h) / ∏ h' ∈ P.erase h, (q h - q h')

/-- Linear factors at poles away from `S` may be moved into the numerator without changing the
simple-pole coefficients at the points of `S`. -/
theorem simplePoleCoefficient_div_prod_of_disjoint (g : ℂ → ℂ) {S T : Finset ℂ}
    (hST : Disjoint S T) {p : ℂ} (hp : p ∈ S) :
    simplePoleCoefficient (fun s => g s / ∏ v ∈ T, (s - v)) S p =
      simplePoleCoefficient g (S ∪ T) p := by
  classical
  have hpT : p ∉ T := Finset.disjoint_left.mp hST hp
  have herase : (S ∪ T).erase p = S.erase p ∪ T := by
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hpT]
  have hdisj : Disjoint (S.erase p) T :=
    Finset.disjoint_of_subset_left (Finset.erase_subset p S) hST
  simp only [simplePoleCoefficient]
  rw [herase, Finset.prod_union hdisj, div_div, mul_comm]

/-- **Moving a vertical segment across simple poles.** Let `g` be holomorphic on the closed
rectangle `b ≤ Re s ≤ a`, `lo ≤ Im s ≤ hi`, and let `f = g / ∏_{p ∈ S} (s - p)` for a finite
set `S` of points in the open strip `b < Re s < a`, none of them at height `lo` or `hi`. Then
the difference of the two vertical segment integrals (with `ds = i dt`) is `2πi` times the sum
of the residues at the poles with `lo < Im p < hi`, plus the difference of the integrals over
the upper and lower horizontal edges. -/
theorem verticalSegmentIntegral_sub_eq_residues (S : Finset ℂ) (g : ℂ → ℂ) {b a lo hi : ℝ}
    (hba : b ≤ a) (hlohi : lo ≤ hi) (hS : ∀ p ∈ S, b < p.re ∧ p.re < a)
    (hSim : ∀ p ∈ S, p.im ≠ lo ∧ p.im ≠ hi)
    (hg : DifferentiableOn ℂ g (Icc b a ×ℂ Icc lo hi)) :
    I * verticalSegmentIntegral (fun s => g s / ∏ p ∈ S, (s - p)) a lo hi -
        I * verticalSegmentIntegral (fun s => g s / ∏ p ∈ S, (s - p)) b lo hi =
      (2 * Real.pi : ℂ) * I * ∑ p ∈ S with lo < p.im ∧ p.im < hi, simplePoleCoefficient g S p +
        (horizontalSegmentIntegral (fun s => g s / ∏ p ∈ S, (s - p)) b a hi -
          horizontalSegmentIntegral (fun s => g s / ∏ p ∈ S, (s - p)) b a lo) := by
  classical
  set Sin : Finset ℂ := S.filter fun p => lo < p.im ∧ p.im < hi with hSin
  set Sout : Finset ℂ := S.filter fun p => ¬ (lo < p.im ∧ p.im < hi) with hSout
  have hdisj : Disjoint Sin Sout := Finset.disjoint_filter_filter_not S S _
  have hunion : Sin ∪ Sout = S := Finset.filter_union_filter_not_eq _ S
  -- The outer poles lie strictly below or strictly above the rectangle.
  have hout : ∀ v ∈ Sout, v.im < lo ∨ hi < v.im := by
    intro v hv
    rw [hSout, Finset.mem_filter] at hv
    obtain ⟨hvlo, hvhi⟩ := hSim v hv.1
    by_cases h1 : lo < v.im
    · right
      exact lt_of_le_of_ne (not_lt.mp fun h2 => hv.2 ⟨h1, h2⟩) (Ne.symm hvhi)
    · left
      exact lt_of_le_of_ne (not_lt.mp h1) hvlo
  set g' : ℂ → ℂ := fun s => g s / ∏ v ∈ Sout, (s - v) with hg'
  have hg'd : DifferentiableOn ℂ g' (Icc b a ×ℂ Icc lo hi) := by
    refine hg.div ?_ ?_
    · exact (Differentiable.differentiableOn
        (Differentiable.fun_finsetProd fun v _ => differentiable_id.sub_const v))
    · intro s hs
      rw [Finset.prod_ne_zero_iff]
      intro v hv hsv
      have him : s.im = v.im := by rw [sub_eq_zero.mp hsv]
      have hs1 : lo ≤ s.im := hs.2.1
      have hs2 : s.im ≤ hi := hs.2.2
      rcases hout v hv with h | h <;> linarith
  have hf : (fun s => g s / ∏ p ∈ S, (s - p)) = fun s => g' s / ∏ p ∈ Sin, (s - p) := by
    funext s
    rw [hg', ← hunion, Finset.prod_union hdisj, div_div, mul_comm]
  have hrect := rectangleBoundaryIntegral_div_prod_sub Sin g' ⟨b, lo⟩ ⟨a, hi⟩
    (fun p hp => by
      rw [hSin, Finset.mem_filter] at hp
      exact ⟨hS p hp.1, hp.2.1, hp.2.2⟩)
    (by
      simp only [uIcc_of_le hba, uIcc_of_le hlohi]
      exact hg'd)
  have hres : ∀ p ∈ Sin, simplePoleCoefficient g' Sin p = simplePoleCoefficient g S p := by
    intro p hp
    rw [hg', simplePoleCoefficient_div_prod_of_disjoint g hdisj hp, hunion]
  rw [Finset.sum_congr rfl hres] at hrect
  rw [hf]
  simp only [rectangleBoundaryIntegral] at hrect
  simp only [verticalSegmentIntegral, horizontalSegmentIntegral]
  rw [← hrect]
  ring

/-- At a pole `q h` of an indexed family of distinct poles, the simple-pole coefficient for the
set of poles is the indexed coefficient. -/
theorem simplePoleCoefficient_image {ι : Type*} [DecidableEq ι] (g : ℂ → ℂ) (P : Finset ι)
    (q : ι → ℂ) (hq : Set.InjOn q P) {h : ι} (hh : h ∈ P) :
    simplePoleCoefficient g (P.image q) (q h) = indexedPoleCoefficient g P q h := by
  have herase : (P.image q).erase (q h) = (P.erase h).image q := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hv, k, hk, rfl⟩
      exact ⟨k, ⟨fun hkh => hv (by rw [hkh]), hk⟩, rfl⟩
    · rintro ⟨k, ⟨hkh, hk⟩, rfl⟩
      exact ⟨fun hqk => hkh (hq hk hh hqk), k, hk, rfl⟩
  have hinj : Set.InjOn q (P.erase h : Finset ι) :=
    hq.mono (Finset.coe_subset.mpr (Finset.erase_subset h P))
  simp only [simplePoleCoefficient, indexedPoleCoefficient, herase]
  rw [Finset.prod_image hinj]

/-- **Moving a vertical segment across indexed simple poles.** The version of
`verticalSegmentIntegral_sub_eq_residues` for poles `q h`, `h ∈ P`, given by an indexing map
that is injective on `P`. -/
theorem verticalSegmentIntegral_sub_eq_indexedResidues {ι : Type*} [DecidableEq ι]
    (P : Finset ι) (q : ι → ℂ) (g : ℂ → ℂ) {b a lo hi : ℝ} (hba : b ≤ a) (hlohi : lo ≤ hi)
    (hq : Set.InjOn q P) (hP : ∀ h ∈ P, b < (q h).re ∧ (q h).re < a)
    (hPim : ∀ h ∈ P, (q h).im ≠ lo ∧ (q h).im ≠ hi)
    (hg : DifferentiableOn ℂ g (Icc b a ×ℂ Icc lo hi)) :
    I * verticalSegmentIntegral (fun s => g s / ∏ h ∈ P, (s - q h)) a lo hi -
        I * verticalSegmentIntegral (fun s => g s / ∏ h ∈ P, (s - q h)) b lo hi =
      (2 * Real.pi : ℂ) * I *
          ∑ h ∈ P with lo < (q h).im ∧ (q h).im < hi, indexedPoleCoefficient g P q h +
        (horizontalSegmentIntegral (fun s => g s / ∏ h ∈ P, (s - q h)) b a hi -
          horizontalSegmentIntegral (fun s => g s / ∏ h ∈ P, (s - q h)) b a lo) := by
  have hprod : (fun s => g s / ∏ h ∈ P, (s - q h)) =
      fun s => g s / ∏ p ∈ P.image q, (s - p) := by
    funext s
    rw [Finset.prod_image hq]
  have hsum : ∑ p ∈ P.image q with lo < p.im ∧ p.im < hi,
        simplePoleCoefficient g (P.image q) p =
      ∑ h ∈ P with lo < (q h).im ∧ (q h).im < hi, indexedPoleCoefficient g P q h := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_image hq]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [simplePoleCoefficient_image g P q hq hh]
  rw [hprod, ← hsum]
  refine verticalSegmentIntegral_sub_eq_residues (P.image q) g hba hlohi ?_ ?_ hg
  · intro p hp
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hp
    exact hP h hh
  · intro p hp
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hp
    exact hPim h hh

/-- **Moving vertical segments in a family.** For almost every parameter `x` the hypotheses of
`verticalSegmentIntegral_sub_eq_residues` hold for the numerator `g x`, the poles `S x` and the
heights `lo x ≤ hi x`. If the two vertical segment integrals and the two horizontal edge
integrals are integrable in `x`, the difference of the parameter integrals of the vertical
segment integrals is `2πi` times the parameter integral of the sums of the residues at the
poles with `lo x < Im p < hi x`, plus the difference of the parameter integrals of the upper
and lower edges. -/
theorem integral_verticalSegmentIntegral_sub_eq_residues {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : X → Finset ℂ) (g : X → ℂ → ℂ) (lo hi : X → ℝ) {b a : ℝ}
    (hba : b ≤ a) (hlohi : ∀ᵐ x ∂μ, lo x ≤ hi x)
    (hS : ∀ᵐ x ∂μ, ∀ p ∈ S x, b < p.re ∧ p.re < a)
    (hSim : ∀ᵐ x ∂μ, ∀ p ∈ S x, p.im ≠ lo x ∧ p.im ≠ hi x)
    (hg : ∀ᵐ x ∂μ, DifferentiableOn ℂ (g x) (Icc b a ×ℂ Icc (lo x) (hi x)))
    (ha : Integrable (fun x =>
      verticalSegmentIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) a (lo x) (hi x)) μ)
    (hb : Integrable (fun x =>
      verticalSegmentIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) b (lo x) (hi x)) μ)
    (htop : Integrable (fun x =>
      horizontalSegmentIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) b a (hi x)) μ)
    (hbot : Integrable (fun x =>
      horizontalSegmentIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) b a (lo x)) μ) :
    I * (∫ x, verticalSegmentIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) a (lo x) (hi x) ∂μ) -
        I * (∫ x, verticalSegmentIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) b (lo x) (hi x)
          ∂μ) =
      (2 * Real.pi : ℂ) * I *
          (∫ x, ∑ p ∈ S x with lo x < p.im ∧ p.im < hi x,
            simplePoleCoefficient (g x) (S x) p ∂μ) +
        ((∫ x, horizontalSegmentIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) b a (hi x) ∂μ) -
          ∫ x, horizontalSegmentIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) b a (lo x) ∂μ) := by
  have hpt : ∀ᵐ x ∂μ,
      (I * verticalSegmentIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) a (lo x) (hi x) -
          I * verticalSegmentIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) b (lo x) (hi x)) -
        (horizontalSegmentIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) b a (hi x) -
          horizontalSegmentIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) b a (lo x)) =
      (2 * Real.pi : ℂ) * I *
        ∑ p ∈ S x with lo x < p.im ∧ p.im < hi x, simplePoleCoefficient (g x) (S x) p := by
    filter_upwards [hlohi, hS, hSim, hg] with x hlohix hSx hSimx hgx
    rw [verticalSegmentIntegral_sub_eq_residues (S x) (g x) hba hlohix hSx hSimx hgx]
    ring
  have hA : Integrable (fun x =>
      I * verticalSegmentIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) a (lo x) (hi x) -
        I * verticalSegmentIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) b (lo x) (hi x)) μ :=
    (ha.const_mul I).sub (hb.const_mul I)
  have hB : Integrable (fun x =>
      horizontalSegmentIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) b a (hi x) -
        horizontalSegmentIntegral (fun s => g x s / ∏ p ∈ S x, (s - p)) b a (lo x)) μ :=
    htop.sub hbot
  have hint := integral_congr_ae hpt
  rw [integral_const_mul, integral_sub hA hB, integral_sub (ha.const_mul I) (hb.const_mul I),
    integral_sub htop hbot, integral_const_mul, integral_const_mul] at hint
  linear_combination hint

/-- **Moving vertical segments across indexed poles in a family.** The family version of
`verticalSegmentIntegral_sub_eq_indexedResidues`: the poles are `q h x`, `h ∈ P`, with `q · x`
injective on `P` for almost every `x`. -/
theorem integral_verticalSegmentIntegral_sub_eq_indexedResidues {X : Type*}
    [MeasurableSpace X] {ι : Type*} [DecidableEq ι] (μ : Measure X) (P : Finset ι)
    (q : ι → X → ℂ) (g : X → ℂ → ℂ) (lo hi : X → ℝ) {b a : ℝ} (hba : b ≤ a)
    (hlohi : ∀ᵐ x ∂μ, lo x ≤ hi x) (hq : ∀ᵐ x ∂μ, Set.InjOn (fun h => q h x) P)
    (hP : ∀ᵐ x ∂μ, ∀ h ∈ P, b < (q h x).re ∧ (q h x).re < a)
    (hPim : ∀ᵐ x ∂μ, ∀ h ∈ P, (q h x).im ≠ lo x ∧ (q h x).im ≠ hi x)
    (hg : ∀ᵐ x ∂μ, DifferentiableOn ℂ (g x) (Icc b a ×ℂ Icc (lo x) (hi x)))
    (ha : Integrable (fun x =>
      verticalSegmentIntegral (fun s => g x s / ∏ h ∈ P, (s - q h x)) a (lo x) (hi x)) μ)
    (hb : Integrable (fun x =>
      verticalSegmentIntegral (fun s => g x s / ∏ h ∈ P, (s - q h x)) b (lo x) (hi x)) μ)
    (htop : Integrable (fun x =>
      horizontalSegmentIntegral (fun s => g x s / ∏ h ∈ P, (s - q h x)) b a (hi x)) μ)
    (hbot : Integrable (fun x =>
      horizontalSegmentIntegral (fun s => g x s / ∏ h ∈ P, (s - q h x)) b a (lo x)) μ) :
    I * (∫ x, verticalSegmentIntegral (fun s => g x s / ∏ h ∈ P, (s - q h x)) a (lo x) (hi x)
          ∂μ) -
        I * (∫ x, verticalSegmentIntegral (fun s => g x s / ∏ h ∈ P, (s - q h x)) b (lo x) (hi x)
          ∂μ) =
      (2 * Real.pi : ℂ) * I *
          (∫ x, ∑ h ∈ P with lo x < (q h x).im ∧ (q h x).im < hi x,
            indexedPoleCoefficient (g x) P (fun k => q k x) h ∂μ) +
        ((∫ x, horizontalSegmentIntegral (fun s => g x s / ∏ h ∈ P, (s - q h x)) b a (hi x)
            ∂μ) -
          ∫ x, horizontalSegmentIntegral (fun s => g x s / ∏ h ∈ P, (s - q h x)) b a (lo x)
            ∂μ) := by
  have hpt : ∀ᵐ x ∂μ,
      (I * verticalSegmentIntegral (fun s => g x s / ∏ h ∈ P, (s - q h x)) a (lo x) (hi x) -
          I * verticalSegmentIntegral (fun s => g x s / ∏ h ∈ P, (s - q h x)) b (lo x) (hi x)) -
        (horizontalSegmentIntegral (fun s => g x s / ∏ h ∈ P, (s - q h x)) b a (hi x) -
          horizontalSegmentIntegral (fun s => g x s / ∏ h ∈ P, (s - q h x)) b a (lo x)) =
      (2 * Real.pi : ℂ) * I *
        ∑ h ∈ P with lo x < (q h x).im ∧ (q h x).im < hi x,
          indexedPoleCoefficient (g x) P (fun k => q k x) h := by
    filter_upwards [hlohi, hq, hP, hPim, hg] with x hlohix hqx hPx hPimx hgx
    rw [verticalSegmentIntegral_sub_eq_indexedResidues P (fun k => q k x) (g x) hba hlohix hqx
      hPx hPimx hgx]
    ring
  have hA : Integrable (fun x =>
      I * verticalSegmentIntegral (fun s => g x s / ∏ h ∈ P, (s - q h x)) a (lo x) (hi x) -
        I * verticalSegmentIntegral (fun s => g x s / ∏ h ∈ P, (s - q h x)) b (lo x) (hi x)) μ :=
    (ha.const_mul I).sub (hb.const_mul I)
  have hB : Integrable (fun x =>
      horizontalSegmentIntegral (fun s => g x s / ∏ h ∈ P, (s - q h x)) b a (hi x) -
        horizontalSegmentIntegral (fun s => g x s / ∏ h ∈ P, (s - q h x)) b a (lo x)) μ :=
    htop.sub hbot
  have hint := integral_congr_ae hpt
  rw [integral_const_mul, integral_sub hA hB, integral_sub (ha.const_mul I) (hb.const_mul I),
    integral_sub htop hbot, integral_const_mul, integral_const_mul] at hint
  linear_combination hint

/-- The parameter integral of the residue sums of
`integral_verticalSegmentIntegral_sub_eq_indexedResidues` splits into one parameter integral
per pole index when each residue term, cut off to the parameters where the pole lies inside
the segment, is integrable. -/
theorem integral_sum_filter_indexedPoleCoefficient {X : Type*} [MeasurableSpace X] {ι : Type*}
    [DecidableEq ι] (μ : Measure X) (P : Finset ι) (q : ι → X → ℂ) (g : X → ℂ → ℂ)
    (lo hi : X → ℝ)
    (hint : ∀ h ∈ P, Integrable (fun x => if lo x < (q h x).im ∧ (q h x).im < hi x then
      indexedPoleCoefficient (g x) P (fun k => q k x) h else 0) μ) :
    ∫ x, ∑ h ∈ P with lo x < (q h x).im ∧ (q h x).im < hi x,
        indexedPoleCoefficient (g x) P (fun k => q k x) h ∂μ =
      ∑ h ∈ P, ∫ x, (if lo x < (q h x).im ∧ (q h x).im < hi x then
        indexedPoleCoefficient (g x) P (fun k => q k x) h else 0) ∂μ := by
  simp_rw [Finset.sum_filter]
  exact integral_finsetSum P hint

end Langlands.Analysis
