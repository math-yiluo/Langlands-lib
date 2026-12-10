import Langlands.Covering.KazhdanPatterson.KPIntertwiningInversionHolomorphy
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningContinuationComparison

/-!
# Normalized flat values in the inversion-root convergence domain

The local denominators of the completed normalization factor continue the
normalization identity across its singular loci inside the strip.
-/

noncomputable section

open Set Filter Metric _root_.Topology _root_.MeasureTheory
open scoped Manifold

namespace Langlands.Analysis.Meromorphic

/-- The product of a meromorphic function and a holomorphic function
is determined on their common domain by agreement with a holomorphic
function on a neighborhood. -/
theorem eq_mul_of_differentiableOn_of_isMeromorphicOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S T : Set E} {F G R : E → ℂ}
    (hS : IsOpen S) (hSc : IsPreconnected S)
    (hF : DifferentiableOn ℂ F S) (hG : DifferentiableOn ℂ G S)
    (hR : IsMeromorphicOn 𝓘(ℂ, E) R T) {x : E} (hx : x ∈ S)
    (heq : ∀ᶠ z in 𝓝 x, z ∈ S → z ∈ T → F z = R z * G z) :
    ∀ z ∈ S, z ∈ T → F z = R z * G z := by
  obtain ⟨hTo, hTd, hRd, hloc⟩ := isMeromorphicOn_iff.mp hR
  have hlocF : HasLocalDenominators F S S := by
    intro t ht
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hS t ht
    exact ⟨ball t δ, isOpen_ball, (convex_ball _ _).isPreconnected, mem_ball_self hδ,
      fun _ => 1, F, differentiableOn_const 1, ⟨t, mem_ball_self hδ, one_ne_zero⟩,
      hF.mono hball, fun _ _ => one_mul _⟩
  have hlocRG : HasLocalDenominators (fun t => R t * G t) (S ∩ T) S := by
    intro t ht
    obtain ⟨W, hWo, hWc, htW, d, k, hd, hne, hk, hdk⟩ := hloc t
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hS.inter hWo) t ⟨ht, htW⟩
    have hballW : ball t δ ⊆ W := fun z hz => (hball hz).2
    have hballS : ball t δ ⊆ S := fun z hz => (hball hz).1
    have hne' : ∃ z ∈ ball t δ, d z ≠ 0 := by
      by_contra! hzero
      obtain ⟨z, hz, hdz⟩ := hne
      exact hdz (eqOn_zero_of_differentiableOn_of_eventuallyEq_zero hWo hWc.isPreconnected hd
        htW (Filter.eventually_of_mem (ball_mem_nhds t hδ) hzero) z hz)
    refine ⟨ball t δ, isOpen_ball, (convex_ball _ _).isPreconnected, mem_ball_self hδ,
      d, fun z => k z * G z, hd.mono hballW, hne', (hk.mono hballW).mul (hG.mono hballS), ?_⟩
    rintro z ⟨⟨-, hzT⟩, hzB⟩
    rw [← mul_assoc, hdk z ⟨hzT, hballW hzB⟩]
  have hstart : ∀ᶠ z in 𝓝 x, z ∈ S → z ∈ S ∩ T → F z = R z * G z :=
    heq.mono fun _ hz hzs hzt => hz hzs hzt.2
  have h := eq_of_hasLocalDenominators hS hSc hS (hS.inter hTo)
    subset_closure (hTd.open_subset_closure_inter hS) hF.continuousOn
    ((hRd.continuousOn.mono inter_subset_right).mul (hG.continuousOn.mono inter_subset_left))
    hlocF hlocRG hx hstart
  exact fun z hz ht => h z hz hz ⟨hz, ht⟩

end Langlands.Analysis.Meromorphic

namespace Langlands.KazhdanPatterson

open Langlands.Analysis.Meromorphic Langlands.Global Langlands.GeneralLinear NumberField KTheory
open Langlands.Covering.GenuineAutomorphic Langlands.KazhdanPatterson.NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

theorem IsKPEisensteinDominant.one_lt_sub {r : ℕ} {l : Fin r → ℝ}
    (hl : IsKPEisensteinDominant l) {i j : Fin r} (hij : i < j) : 1 < l i - l j := by
  have hstep : ∀ d : ℕ, ∀ k m : Fin r, m.val = k.val + d + 1 → 1 < l k - l m := by
    intro d
    induction d with
    | zero =>
      intro k m hkm
      exact hl k m (by omega)
    | succ d ih =>
      intro k m hkm
      let a : Fin r := ⟨k.val + d + 1, by omega⟩
      have h₁ := ih k a rfl
      have h₂ := hl a m (by dsimp [a]; omega)
      linarith
  exact hstep (j.val - i.val - 1) i j (by have := Fin.lt_def.mp hij; omega)

/-- The full dominant chamber is contained in the inversion-root
convergence domain for every permutation. -/
theorem kpEisensteinConvergenceSet_subset_inversionConvergence
    {r : ℕ} (w : Equiv.Perm (Fin r)) (l : Fin r → ℝ) :
    kpEisensteinConvergenceSet l ⊆ kpIntertwiningInversionConvergenceSet w l :=
  fun _ hν p hp => IsKPEisensteinDominant.one_lt_sub hν
    ((mem_permutationInversions_iff r w p).mp hp).1

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type v}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
  {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {χ : Fin r → Fin r → HeckeCharacter K} {Λ : Fin r → Fin r → ℂ → ℂ}

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "V" => (Fin r → ℂ)

private abbrev normalizedStrip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1}

/-- On the normalization strip, the normalization identity holds at regular
values wherever the integral converges by the inversion-root criterion. -/
def KPNormalizedFlatInversionComparisonStatement
    (N : Equiv.Perm (Fin r) → (E → ℂ) → E → ℂ) (l : Fin r → ℝ)
    (Λ : Fin r → Fin r → ℂ → ℂ) (w : Equiv.Perm (Fin r)) (F : V → E → ℂ) : Prop :=
  letI := D.adelicTopology
  ∀ ν ∈ normalizedStrip n l ∩ kpIntertwiningInversionConvergenceSet w l,
    IsKPIntertwiningNormalizationRegular n Λ ν → ∀ g : E,
      N w (F ν) g = kpIntertwiningNormalizationFactor n Λ w ν *
        borelIntertwiningIntegral U μ w (F ν) g

theorem IsKPNormalizedIntertwiningFamily.eq_factor_mul_integral_of_inversions
    (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
    (hμ : IsCovolumeOneAdeleHaar μ)
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
    (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))
    (w : Equiv.Perm (Fin r)) {f : E → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {F : V → E → ℂ} (hF : IsFlatBorelFamily P f F) :
    KPNormalizedFlatInversionComparisonStatement (hOpen := hOpen) (hπ := hπ)
      (hA := hA) (hσ := hσ) (μ := μ) N l Λ w F := by
  let := D.adelicTopology
  let C := normalizedStrip n l ∩ kpIntertwiningInversionConvergenceSet w l
  have hCo : IsOpen C := (isOpen_strip n l).inter (isOpen_kpIntertwiningInversionConvergenceSet w l)
  have hCc : IsPreconnected C :=
    ((convex_strip n l).inter (convex_kpIntertwiningInversionConvergenceSet w l)).isPreconnected
  have hdomC : kpEisensteinConvergenceSet l ⊆ C := fun _ hν =>
    ⟨mem_strip_of_dominant n hν, kpEisensteinConvergenceSet_subset_inversionConvergence w l hν⟩
  intro ν hν hreg g
  have hNhol := (hN.differentiableOn_flatValue hω hl hχ hχinv hΛ w hf hF g).mono
    (inter_subset_left : C ⊆ normalizedStrip n l)
  have hIhol : DifferentiableOn ℂ (fun z => borelIntertwiningIntegral U μ w (F z) g) C := by
    rw [hF.eq_flatBorelFamily]
    exact (differentiableOn_borelIntertwiningIntegral_flatBorelFamily_of_inversions
      D hOpen hπ hA σ hσ μ w l f g hμ hf.1.1
      (kpEisensteinSection_exists_norm_le_iwasawaWeight D hA hOpen hπ c σ hσ hω hl hf)).mono
      inter_subset_right
  refine eq_mul_of_differentiableOn_of_isMeromorphicOn hCo hCc hNhol hIhol
    (isMeromorphicOn_kpIntertwiningNormalizationFactor hΛ w)
    (hdomC (dominant_basePoint l)) ?_ ν hν hreg
  filter_upwards [eventually_dominant (dominant_basePoint l)] with z hz _ hzreg
  exact hN.eq_factor_mul_integral hω hl hχ hχinv hΛ w hf hF hz hzreg g

end Langlands.KazhdanPatterson
