import Langlands.Covering.KazhdanPatterson.KPPartialLongSphericalFactor
import Langlands.Covering.KazhdanPatterson.KPIntertwiningInducedLaw

/-! # The completed spherical quotient and the restricted long intertwining integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField KTheory
open Langlands.Global.IwasawaWeightPlaceFactorization (IsIntegralOutside)
open Langlands.Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal Classical

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K (m + 1) →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K (m + 1) γ)

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
set_option hygiene false in
local notation "p" => kpNumberFieldAdelicProjection D
local notation "w₀" => (Fin.revPerm : Equiv.Perm (Fin (m + 1)))
set_option hygiene false in
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "places(" S ")" => Finset.disjSum S (Finset.univ : Finset (NumberField.InfinitePlace K))
local notation "roots₊" => (Finset.univ.filter (fun ij : Fin (m + 1) × Fin (m + 1) =>
  Prod.fst ij < Prod.snd ij))

/-- The chamber where every positive root gap of the real twisted exponent is positive. -/
def kpExceptionalIntertwiningChamber {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | StrictAnti fun i => l i + (ν i).re}

/-- The restricted long integral of a flat section with the target Iwasawa height removed. -/
def kpPlaceSetNormalizedLongIntertwining (μ : @Measure (Adeles K) (borel (Adeles K)))
    (S : Finset (Global.FinitePlace K)) (f : D.cocycle.Extension → ℂ) (ν : Fin (m + 1) → ℂ) :
    D.cocycle.Extension → ℂ :=
  letI := D.adelicTopology
  flatBorelFamily p
    (kpPlaceSetIntertwiningIntegral D hOpen hπ hA σ hσ μ S w₀ (flatBorelFamily p f ν))
    (-fun i => ν (w₀⁻¹ i))

variable (c : ℤ)
  {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin (m + 1) → ℝ}
  (hl : IsKPEisensteinExponent D c ω l)
  {H : Subgroup D.cocycle.Extension} (hc : kpPowerCenterPreimage D c ≤ H)
  (hB : H ≤ borelPreimage p)
  {ω' : H →* ℂˣ} (hω' : IsKPStarCharacter D c σ H hc ω ω')
  {f : D.cocycle.Extension → ℂ}
  (hf : f ∈ (letI := D.adelicTopology; borelInducedFunctions p U H hB ω'))
  (μ : @Measure (Adeles K) (borel (Adeles K)))
  (hμ : @Measure.IsAddHaarMeasure (Adeles K) _ _ (borel (Adeles K)) μ)

include hl hω' hf hμ in
/-- The restricted flat long integral with target height removed is holomorphic throughout
the chamber of positive real root gaps. -/
theorem differentiableOn_kpPlaceSetNormalizedLongIntertwining
    (S : Finset (Global.FinitePlace K)) (x : D.cocycle.Extension) (hx : IsIntegralOutside S (p x)) :
    DifferentiableOn ℂ (fun ν => kpPlaceSetNormalizedLongIntertwining D hOpen hπ hA σ hσ μ S f ν x)
      (kpExceptionalIntertwiningChamber l) := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  let : Measure.IsAddHaarMeasure μ := hμ
  let t := (exists_isBorelIwasawaDiagonal (p x)).choose
  have hHeight : Differentiable ℂ (fun ν : Fin (m + 1) → ℂ =>
      borelHeightCharacter (-fun i => ν (w₀⁻¹ i)) t) :=
    (differentiable_borelHeightCharacter t).comp
      (differentiable_pi.2 fun i => differentiable_apply (w₀⁻¹ i)).neg
  have hI := differentiableOn_kpPlaceSetIntertwiningIntegral D c hOpen hπ hA σ hσ
    hl hc hB hω' hf μ S w₀ x hx
  have hdom : kpExceptionalIntertwiningChamber l ⊆
      {ν | ∀ i j : Fin (m + 1), j.val = i.val + 1 → l j + (ν j).re < l i + (ν i).re} :=
    fun _ hν i j hij => hν (show i < j from Fin.lt_def.mpr (by omega))
  exact hHeight.differentiableOn.mul (hI.mono hdom)

set_option maxHeartbeats 650000 in
include hl hω' hf hμ in
/-- Given the local spherical evaluations outside `S`, the height-normalized long intertwining
integral factors in the common region of absolute convergence. The remaining factor is the
restricted integral times a holomorphic, nonvanishing correction on the positive chamber. -/
theorem exists_kpPlaceSetNormalizedLongSphericalFactor
    (χ : Fin (m + 1) → Fin (m + 1) → HeckeCharacter K) (Λ : Fin (m + 1) → Fin (m + 1) → ℂ → ℂ)
    (hΛ : ∀ i j, i < j → (χ i j).IsCompletedLFunction (Λ i j))
    (k : Fin (m + 1) → Fin (m + 1) → ℕ)
    (hk : ∀ i j, i < j → (k i j : ℝ) = (n : ℝ) * (l i - l j))
    (hχ : ∀ i j, i < j → ∀ x : Ideles K, ((χ i j).onIdeles x : ℂ) =
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ k i j) :
    ∃ (E : Finset (Global.FinitePlace K) → D.cocycle.Extension → (Fin (m + 1) → ℂ) → ℂ) (B : ℝ),
      (∀ S x, IsIntegralOutside S (p x) →
        DifferentiableOn ℂ (E S x) (kpExceptionalIntertwiningChamber l)) ∧
      (∀ S x ν, ν ∈ kpExceptionalIntertwiningChamber l →
        (E S x ν ≠ 0 ↔ kpPlaceSetNormalizedLongIntertwining D hOpen hπ hA σ hσ μ S f ν x ≠ 0)) ∧
      ∀ (ν : Fin (m + 1) → ℂ), (∀ i j, i < j → B < ((n : ℂ) * (ν i - ν j)).re) →
        ∀ (S : Finset (Global.FinitePlace K))
          (_ : ∀ q ∉ S, (Sum.inl q : V) ∈ kpNumberFieldTamePlaces n)
          (μv : ∀ q : Global.FinitePlace K, @Measure (F (.inl q)) (borel (F (.inl q)))),
          (∀ q, IsKPPlaceHaar (.inl q) (μv q)) →
          ∀ (Φ : ∀ v, (D.localCocycle v).Extension → ℂ),
            (∀ v ∉ places(S), ∀ z ∈ D.liftedLevel v, Φ v z = 1) →
            (∀ q ∉ S, ∀ z ∈ D.liftedLevel (.inl q), ∀ y, Φ (.inl q) (y * z) = Φ (.inl q) y) →
            (∀ y : D.RestrictedLocalCovers, flatBorelFamily p f ν (D.coverMap y) = ∏ᶠ v, Φ v (y v)) →
            (∀ q ∉ S, kpLocalLongIntertwiningAtOne D hA (.inl q) (μv q) (Φ (.inl q)) =
              kpFinitePlaceLongSphericalFactor (n := n) q χ ν) →
            ∀ (x xb : D.RestrictedLocalCovers),
              (∀ v ∉ places(S), x v ∈ D.liftedLevel v) →
              D.coverMap xb = (σ (GroupScheme.GeneralLinear.permGL K w₀))⁻¹ →
              (∀ q ∉ S, xb (.inl q) ∈ D.liftedLevel (.inl q)) →
              (letI := D.adelicTopology
               letI : MeasurableSpace (Adeles K) := borel (Adeles K)
               Integrable (borelIntertwiningIntegrand U w₀ (flatBorelFamily p f ν) (D.coverMap x))
                 (Measure.pi fun _ => μ)) →
              (∏ ij ∈ roots₊, Λ ij.1 ij.2 (n * (ν ij.1 - ν ij.2))) ≠ 0 ∧
              (∏ ij ∈ roots₊, Λ ij.1 ij.2 (1 + n * (ν ij.1 - ν ij.2))) *
                kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w₀ (flatBorelFamily p f ν) ν (D.coverMap x) =
              (∏ ij ∈ roots₊, Λ ij.1 ij.2 (n * (ν ij.1 - ν ij.2))) * E S (D.coverMap x) ν := by
  let := D.adelicTopology
  obtain ⟨C, B₀, hC, hCne, hcomp⟩ :=
    exists_kpPartialLongSphericalFactor_completion_of_eq_full_pow (n := n) χ Λ hΛ k hχ
  obtain ⟨B₁, hP⟩ := exists_hasProd_kpFinitePlaceLongSphericalFactor (n := n) χ
  let R S x ν := kpPlaceSetNormalizedLongIntertwining D hOpen hπ hA σ hσ μ S f ν x
  have hpos (ν : Fin (m + 1) → ℂ) (hν : ν ∈ kpExceptionalIntertwiningChamber l)
      (i j : Fin (m + 1)) (hij : i < j) : 0 < (k i j : ℝ) + ((n : ℂ) * (ν i - ν j)).re := by
    simp only [hk i j hij, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero, Complex.sub_re]
    rw [← mul_add]
    exact mul_pos (Nat.cast_pos.mpr (NeZero.pos n))
      (show 0 < l i - l j + ((ν i).re - (ν j).re) from by linarith [hν hij])
  refine ⟨fun S x ν => C S ν * R S x ν, max B₀ B₁, ?_, ?_, ?_⟩
  · intro S x hx
    exact ((hC S).mono fun ν hν => hpos ν hν).mul
      (differentiableOn_kpPlaceSetNormalizedLongIntertwining D hOpen hπ hA σ hσ c hl hc hB hω' hf μ hμ S x hx)
  · intro S x ν hν
    exact mul_ne_zero_iff_left (hCne S ν (hpos ν hν))
  · intro ν hν S hS μv hμv Φ hΦ hRight hfΦ hloc x xb hx hxb hxbL hint
    have hprod := (hP S ν fun i j hij => (le_max_right B₀ B₁).trans_lt (hν i j hij)).1
    have hI := borelIntertwiningIntegral_eq_hasProd_mul_kpPlaceSetIntertwiningIntegral D hA hOpen
      hπ σ hσ μ hμ S hS μv hμv (flatBorelFamily p f ν) Φ hΦ hRight hfΦ x xb hx hxb hxbL hint
      (hprod.congr_fun fun q => hloc q.1 q.2)
    have hN :
        kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w₀ (flatBorelFamily p f ν) ν (D.coverMap x) =
        kpPartialLongSphericalFactor (n := n) χ S ν * R S (D.coverMap x) ν := by
      simp only [kpNormalizedIntertwining, R, kpPlaceSetNormalizedLongIntertwining,
        flatBorelFamily_eq_borelIwasawaHeightCharacter, hI]
      ring
    obtain ⟨hne, heq⟩ := hcomp S ν fun i j hij => (le_max_left B₀ B₁).trans_lt (hν i j hij)
    refine ⟨hne, ?_⟩
    rw [hN, ← mul_assoc]
    exact (congrArg (· * R S (D.coverMap x) ν) heq).trans (mul_assoc _ _ _)

end Langlands.KazhdanPatterson
