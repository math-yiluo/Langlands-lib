import Langlands.Covering.KazhdanPatterson.KPBorelCuspidalSupportStepReduction
import Langlands.Global.AdelicGLIwasawaWeights

/-!
# The induction step of detection by cuspidal components, from three inputs

On the adelic cover of a Kazhdan–Patterson cocycle datum, this module defines the block
logarithmic height `blockLogHeight P` on `GL_r(𝔸_K)` and the test functions
`kpConstantTermTest`, the conjugate of the constant term along `P` times a cutoff in the block
height. It states three inputs about these test functions and proves that together they imply
`KPBlockConstantTermCuspidalStepStatement`.

* `KPConstantTermTestCuspidalStatement`: when the constant terms along all strictly finer shapes
  vanish, the test function is a cuspidal test function along `P` (`IsKPCuspidalTest`).
* `KPConstantTermTestDecayStatement`: when moreover the cutoff has compact support, there are a
  Haar measure and a fundamental domain of the lifted rational points on which the
  pseudo-Eisenstein majorant of the test function is rapidly decreasing.
* `KPConstantTermTestUnfoldingStatement`: for a nonnegative compactly supported cutoff, if the
  pairing of a smooth metaplectic form with the pseudo-Eisenstein series of its test function
  vanishes, then the constant term times the cutoff vanishes.

See the paired Markdown.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter Set Langlands.Global Langlands.Covering.GenuineAutomorphic _root_.MeasureTheory
open Langlands.GeneralLinear NumberField
open NormalizedTwoCocycle.Extension (projection)
open scoped ENNReal NNReal

attribute [local instance] trivialCoefficientAction

set_option linter.style.haveILetI false

universe u w

section Height

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

/-- The block logarithmic height `H_P(g)` of `g ∈ GL_r(𝔸_K)` for the block shape `P`: its
coordinate `j` is the sum of the logarithms of the idele norms of the diagonal entries in block
`j` of the upper triangular factor `b` of an Iwasawa factorization `g = b k`
(`PrimitiveAdelicHeight.iwasawaNorm`), that is `log |det b_j|_𝔸` for the diagonal block `b_j`. -/
def blockLogHeight (P : BlockShape r) (g : AdelicGL K r) : Fin P.length → ℝ :=
  fun j => ∑ i : Fin (P.size j),
    Real.log ((PrimitiveAdelicHeight.iwasawaNorm K r (P.index j i) g : ℝ≥0) : ℝ)

end Height

section Test

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w} [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

/-- The test function attached to the constant term along `P` and a cutoff `b` on the block
heights: `e ↦ conj (φ_P e) * b (H_P (p e))`, where `φ_P = blockConstantTerm U P φ` for
`U = kpNumberFieldUnipotentLiftFamily`, `p = kpNumberFieldAdelicProjection D` and
`H_P = blockLogHeight P`. -/
def kpConstantTermTest (P : BlockShape r) (φ : D.cocycle.Extension → ℂ)
    (b : (Fin P.length → ℝ) → ℝ) (e : D.cocycle.Extension) : ℂ :=
  letI := D.adelicTopology
  starRingEnd ℂ (blockConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) P φ e) *
    (b (blockLogHeight P (kpNumberFieldAdelicProjection D e)) : ℂ)

end Test

/-- The test function of a constant term is a cuspidal test function. For a smooth metaplectic
form `φ` and a block shape `P` such that the constant terms of `φ` along all block shapes `Q` with
`P.cuts ⊂ Q.cuts` vanish, and for every continuous cutoff `b`, the function
`kpConstantTermTest D hOpen hπ hA σ hσ P φ b` satisfies `IsKPCuspidalTest` along `P`. -/
def KPConstantTermTestCuspidalStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (r : ℕ) (A : Type w) [CommGroup A] [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (ε : A →* ℂˣ) (φ : D.cocycle.Extension → ℂ) (P : BlockShape r)
    (b : (Fin P.length → ℝ) → ℝ),
    letI := D.adelicTopology
    IsKPSmoothMetaplecticForm D σ ε φ →
    (∀ Q : BlockShape r, P.cuts ⊂ Q.cuts →
      blockConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) Q φ = 0) →
    Continuous b →
    IsKPCuspidalTest D hOpen hπ hA σ hσ P (kpConstantTermTest D hOpen hπ hA σ hσ P φ b)

/-- Rapid decrease of the pseudo-Eisenstein majorant of the test function of a constant term.
For a smooth metaplectic form `φ` and a block shape `P` such that the constant terms of `φ` along
all block shapes `Q` with `P.cuts ⊂ Q.cuts` vanish, and for every continuous compactly supported
cutoff `b`, there are a left Haar measure `μ` on the adelic cover (with its Borel σ-algebra) and a
fundamental domain `F` of the left action of `σ (GL_r(K))` such that, for every `N`, the integral
over `F` of the `N`-th power of the adelic matrix height times
`∑_{γ ∈ P(K) \ GL_r(K)} |χ (σ γ g)|`, `χ = kpConstantTermTest D hOpen hπ hA σ hσ P φ b`, is
finite. -/
def KPConstantTermTestDecayStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (r : ℕ) (A : Type w) [CommGroup A] [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (ε : A →* ℂˣ) (φ : D.cocycle.Extension → ℂ) (P : BlockShape r)
    (b : (Fin P.length → ℝ) → ℝ),
    letI := D.adelicTopology
    letI : MeasurableSpace D.cocycle.Extension := borel _
    IsKPSmoothMetaplecticForm D σ ε φ →
    (∀ Q : BlockShape r, P.cuts ⊂ Q.cuts →
      blockConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) Q φ = 0) →
    Continuous b → HasCompactSupport b →
    ∃ μ : Measure D.cocycle.Extension, μ.IsHaarMeasure ∧
      ∃ F : Set D.cocycle.Extension, IsFundamentalDomain σ.range F μ ∧
        ∀ N : ℕ, ∫⁻ g in F, ENNReal.ofReal
            (AdelicMatrixHeight.height K r (kpNumberFieldAdelicProjection D g) ^ N) *
          ∑' c : RationalParabolicCosets K P,
            ‖kpConstantTermTest D hOpen hπ hA σ hσ P φ b (σ (Quotient.out c) * g)‖ₑ ∂μ < ∞

/-- Unfolding and positivity for the test function of a constant term. Let `φ` be a smooth
metaplectic form, `P` a block shape, `b ≥ 0` a continuous compactly supported cutoff such that
`χ = kpConstantTermTest D hOpen hπ hA σ hσ P φ b` is a cuspidal test function along `P`, `μ` a
left Haar measure on the adelic cover and `F` a fundamental domain of `σ (GL_r(K))` on which the
pseudo-Eisenstein majorant of `χ` is rapidly decreasing. If
`∫_F φ g * genuineEisensteinSeries σ P χ g dμ = 0`, then `φ_P e * b (H_P (p e)) = 0` for every
`e`, where `φ_P = blockConstantTerm U P φ`. -/
def KPConstantTermTestUnfoldingStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (r : ℕ) (A : Type w) [CommGroup A] [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (ε : A →* ℂˣ) (φ : D.cocycle.Extension → ℂ) (P : BlockShape r)
    (b : (Fin P.length → ℝ) → ℝ),
    letI := D.adelicTopology
    letI : MeasurableSpace D.cocycle.Extension := borel _
    IsKPSmoothMetaplecticForm D σ ε φ →
    Continuous b → HasCompactSupport b → (∀ x, 0 ≤ b x) →
    IsKPCuspidalTest D hOpen hπ hA σ hσ P (kpConstantTermTest D hOpen hπ hA σ hσ P φ b) →
    ∀ μ : Measure D.cocycle.Extension, μ.IsHaarMeasure →
    ∀ F : Set D.cocycle.Extension, IsFundamentalDomain σ.range F μ →
    (∀ N : ℕ, ∫⁻ g in F, ENNReal.ofReal
        (AdelicMatrixHeight.height K r (kpNumberFieldAdelicProjection D g) ^ N) *
      ∑' c : RationalParabolicCosets K P,
        ‖kpConstantTermTest D hOpen hπ hA σ hσ P φ b (σ (Quotient.out c) * g)‖ₑ ∂μ < ∞) →
    ∫ g in F, φ g *
      genuineEisensteinSeries σ P (kpConstantTermTest D hOpen hπ hA σ hσ P φ b) g ∂μ = 0 →
    ∀ e, blockConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) P φ e *
      (b (blockLogHeight P (kpNumberFieldAdelicProjection D e)) : ℂ) = 0

/-- A continuous, nonnegative, compactly supported bump on `ℝ^k` with value `1` at `x₀`. -/
theorem exists_bump_eq_one {k : ℕ} (x₀ : Fin k → ℝ) :
    ∃ b : (Fin k → ℝ) → ℝ, Continuous b ∧ HasCompactSupport b ∧ (∀ x, 0 ≤ b x) ∧ b x₀ = 1 := by
  refine ⟨fun x => max 0 (1 - dist x x₀), ?_, ?_, fun x => le_max_left _ _, by simp⟩
  · exact continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ 1) ?_
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall]
    by_contra h
    apply hx
    have : 1 - dist x x₀ ≤ 0 := by linarith [not_le.mp h]
    simp [this]

/-- The three inputs imply the induction step of detection by cuspidal components. -/
theorem kpBlockConstantTermCuspidalStep_of_inputs
    (hcusp : KPConstantTermTestCuspidalStatement.{u, w})
    (hdecay : KPConstantTermTestDecayStatement.{u, w})
    (hunfold : KPConstantTermTestUnfoldingStatement.{u, w}) :
    KPBlockConstantTermCuspidalStepStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D _ _ hOpen hπ hA σ hσ ε φ P hφ _ hfiner hcomp
  let _ := D.adelicTopology
  let _ : MeasurableSpace D.cocycle.Extension := borel _
  funext e₀
  by_contra hne
  obtain ⟨b, hbc, hbs, hb0, hb1⟩ :=
    exists_bump_eq_one (blockLogHeight P (kpNumberFieldAdelicProjection D e₀))
  have htest := hcusp K n r A D hOpen hπ hA σ hσ ε φ P b hφ hfiner hbc
  obtain ⟨μ, hμ, F, hF, hmaj⟩ := hdecay K n r A D hOpen hπ hA σ hσ ε φ P b hφ hfiner hbc hbs
  have hzero := (hcomp μ hμ F hF _ htest hmaj).2
  have h := hunfold K n r A D hOpen hπ hA σ hσ ε φ P b hφ hbc hbs hb0 htest μ hμ F hF hmaj hzero e₀
  rw [hb1, Complex.ofReal_one, mul_one] at h
  exact hne h

end Langlands.KazhdanPatterson
