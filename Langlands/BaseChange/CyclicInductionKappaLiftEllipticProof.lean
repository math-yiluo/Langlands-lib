import Langlands.BaseChange.CyclicInductionKappaLiftEllipticStatement
import Langlands.BaseChange.CyclicInductionEllipticTestSupport
import Langlands.BaseChange.CyclicInductionGaloisConjugacy
import Langlands.BaseChange.CyclicInductionLocalizedTests
import Langlands.BaseChange.DiscreteSeriesEllipticTraceSum
import Langlands.BaseChange.EllipticTraceDetermination
import Langlands.BaseChange.RegularEllipticOpen
import Langlands.Representation.Classification.InverseTransposeAnalyticProof
import Langlands.Representation.CuspidalSupport.AssociationReduction

/-!
# `κ`-lifts of discrete series are `κ`-elliptic

This file proves `CyclicInductionKappaLiftEllipticStatement` (Henniart–Herb 1995, 5.3, first
sentence of the proof of Corollary 2). Let `τ` be an irreducible square-integrable
representation of `GL_m(E)` and `S(x) = ∑_{k < d} Θ(σ₀^k x)` the sum of the character functions
of its Galois conjugates. The conjugates are again irreducible and square-integrable, so their
characters have a nonzero sum on some test function supported in the regular elliptic set
(`exists_ellipticSupported_sum_distribution_ne_zero`); hence `S(t₀) ≠ 0` at a regular elliptic
`t₀`, and, `S` being locally constant there, `S(δ) ≠ 0` at a point `δ` of `ellipticTestLocus b m`.
The localized matching tests of `exists_localizedKappaMatchingTests` near `δ` give `φ`, supported
in the regular elliptic set of `GL_{md}(F)`, and a matching `f` with `tr τ(f)` a nonzero multiple
of `S(δ)`. The character identity of `IsKappaLift` then gives `tr(π(φ) ∘ A) = c · tr τ(f) ≠ 0`.

See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands Filter
open scoped _root_.Topology

universe u v uV uW

/-- **`κ`-lifts of discrete series are `κ`-elliptic** (Henniart–Herb 1995, 5.3, proof of
Corollary 2). For an irreducible square-integrable `τ`, the sum `S` of the character functions of
the Galois conjugates of `τ` is nonzero at a regular elliptic element, because the sum of the
characters of these conjugates is nonzero on a test function supported in the regular elliptic
set. `S` is locally constant there, so `S(δ) ≠ 0` for some `δ ∈ ellipticTestLocus b m`. The
localized matching tests near `δ` and its conjugates, with supports on which every `Θ ∘ σ₀^k` is
constant, give `φ` supported in the regular elliptic set and a matching `f` with
`tr τ(f) = a · S(δ)`, `a ≠ 0`. The character identity of `IsKappaLift` gives
`tr(π(φ) ∘ A) = c · a · S(δ) ≠ 0`. -/
theorem cyclicInductionKappaLiftElliptic :
    CyclicInductionKappaLiftEllipticStatement.{u, v, uV, uW} := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hσ hm κ _ hκ b e₀ he₀ hfix W _ _ τ V _ _ π hπ A c
    hirr hτ _
  have := LocalFieldTopology.generalLinear_t2Space F (m * d)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
  have := LocalFieldTopology.generalLinear_t2Space E m
  have := LocalFieldTopology.generalLinear_locallyCompactSpace E m
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
  intro hlift
  let _ : MeasurableSpace (GeneralLinear (m * d) F) := borel _
  have _ : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear m E) := borel _
  have _ : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
  intro μG _
  classical
  obtain ⟨μH, hμH⟩ : ∃ μH : Measure (GeneralLinear m E), μH.IsHaarMeasure :=
    ⟨Measure.haar, inferInstance⟩
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have hd : 0 < d := hσ.pos
  have : NeZero d := ⟨hd.ne'⟩
  let Vt := ellipticTestLocus b m
  have hVo : IsOpen Vt := isOpen_ellipticTestLocus b m
  -- the entrywise Galois action
  let s : ℕ → GeneralLinear m E → GeneralLinear m E := fun k => entrywiseAut (σ₀ ^ k) m
  have hscont (k : ℕ) : Continuous (s k) :=
    (TwistedVanDijk.entrywiseContinuousAut (σ₀ ^ k) m).continuous
  have hsV (k : ℕ) {x : GeneralLinear m E} (hx : x ∈ Vt) : s k x ∈ Vt :=
    entrywiseAut_mem_ellipticTestLocus b _ hx
  -- a character function of `τ`, locally constant near regular semisimple elements
  obtain ⟨Θ, hΘ, hΘloc⟩ := characterLocalIntegrability E m τ hτ.isAdmissible hirr
  have hΘsloc (k : ℕ) {x : GeneralLinear m E} (hx : x ∈ Vt) :
      ∀ᶠ y in 𝓝 x, Θ (s k y) = Θ (s k x) :=
    ((hscont k).tendsto x).eventually
      (hΘloc (s k x) (properties_of_mem_ellipticTestLocus hσ b (hsV k hx)).1.1)
  let S : GeneralLinear m E → ℂ := fun x => ∑ k : Fin d, Θ (s k x)
  -- a regular elliptic point at which the sum of the conjugate characters does not vanish
  obtain ⟨t₀, ht₀, ht₀S⟩ : ∃ t₀, IsRegularElliptic t₀ ∧ S t₀ ≠ 0 := by
    let ρ : Fin d → Representation ℂ (GeneralLinear m E) W :=
      fun k => τ.comp (entrywiseAut (σ₀ ^ (k : ℕ)) m).toMonoidHom
    have hirrρ (k : Fin d) : (ρ k).IsIrreducible :=
      (CuspidalSupport.isIrreducible_comp_mulEquiv_iff τ _).2 hirr
    have hsqρ (k : Fin d) : IsSquareIntegrable (ρ k) := by
      let := centralQuotientMeasurableSpace E m
      have := centralQuotientBorelSpace E m
      intro μ _
      exact isSquareIntegrableModCenter_comp_continuousMulEquiv τ
        (TwistedVanDijk.entrywiseContinuousAut (σ₀ ^ (k : ℕ)) m) μ (hτ _)
    obtain ⟨φ₀, hφ₀ell, hφ₀⟩ :=
      exists_ellipticSupported_sum_distribution_ne_zero hm μH ρ hirrρ hsqρ ⟨0, hd⟩
    have hΘk (k : Fin d) := hΘ.comp_entrywiseAut (σ₀ ^ (k : ℕ)) (hsqρ k).isAdmissible
    have hint (k : Fin d) : Integrable (fun x => φ₀ x * Θ (s k x)) μH :=
      (hΘk k μH).1.integrable_smul_left_of_hasCompactSupport φ₀.locallyConstant.continuous
        φ₀.hasCompactSupport
    by_contra hcon
    push Not at hcon
    apply hφ₀
    have hsumeq : ∑ k : Fin d, Character.distribution μH (ρ k) (hsqρ k).isAdmissible φ₀ =
        ∑ k : Fin d, ∫ x, φ₀ x * Θ (s k x) ∂μH :=
      Finset.sum_congr rfl fun k _ => (hΘk k μH).2 φ₀
    rw [hsumeq, ← integral_finsetSum _ fun k _ => hint k]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    change ∑ k : Fin d, φ₀ x * Θ (s k x) = 0
    rw [← Finset.mul_sum]
    by_cases hx : φ₀ x = 0
    · simp [hx]
    · exact mul_eq_zero_of_right _ (hcon x (hφ₀ell x hx))
  -- a point of `Vt` near `t₀` at which the sum of the conjugate characters does not vanish
  obtain ⟨δ, hδV, hδS⟩ : ∃ δ ∈ Vt, S δ ≠ 0 := by
    have hreg (k : ℕ) : IsRegularSemisimple (s k t₀) := by
      change (entrywiseAut (σ₀ ^ k) m t₀ : Matrix (Fin m) (Fin m) E).charpoly.Separable
      rw [charpoly_entrywiseAut]
      exact ht₀.1.map
    have hN : ∀ᶠ y in 𝓝 t₀, S y = S t₀ := by
      have h : ∀ᶠ y in 𝓝 t₀, ∀ k : Fin d, Θ (s k y) = Θ (s k t₀) :=
        Filter.eventually_all.2 fun k => ((hscont k).tendsto t₀).eventually (hΘloc _ (hreg k))
      filter_upwards [h] with y hy
      exact Finset.sum_congr rfl fun k _ => hy k
    obtain ⟨δ, hδN, hδV⟩ := exists_mem_ellipticTestLocus hσ b hm ht₀ hN
    have hδN' : S δ = S t₀ := hδN
    exact ⟨δ, hδV, hδN' ▸ ht₀S⟩
  -- the localized matching tests near `δ` and its conjugates
  have hι : IsRegularElliptic (restrictionEmbedding b m δ) := hδV.1
  let U : Set (GeneralLinear (m * d) F) := {g | IsRegularElliptic g}
  have hUo : IsOpen U := isOpen_regularElliptic F (m * d)
  let U' : Fin d → Set (GeneralLinear m E) := fun i =>
    interior (Vt ∩ {x | ∀ k : Fin d, Θ (s k x) = Θ (s k (s i δ))})
  have hU'γ (i : Fin d) : s i δ ∈ U' i := by
    rw [mem_interior_iff_mem_nhds]
    exact Filter.inter_mem (hVo.mem_nhds (hsV i hδV))
      (Filter.eventually_all.2 fun k => hΘsloc k (hsV i hδV))
  obtain ⟨φ, f, a₀, hφreg, hfreg, hmatch, hφU, hfU, ha₀, -, hfint⟩ :=
    exists_localizedKappaMatchingTests b κ hσ hκ he₀ hfix hι μG μH U U' hUo hι
      (fun _ => isOpen_interior) hU'γ
  -- the integrals of the `f i` agree
  have hfi (i : Fin d) : Integrable (fun x => f i x) μH :=
    (f i).locallyConstant.continuous.integrable_of_hasCompactSupport (f i).hasCompactSupport
  set c₀ : ℂ := ∫ x, f ⟨0, hd⟩ x ∂μH with hc₀
  have hΔ : star (inductionTransferFactor b κ σ₀ e₀ δ) ≠ 0 := by
    intro h0
    apply ha₀
    rw [← hfint ⟨0, hd⟩, h0, mul_zero]
  have hfc (i : Fin d) : ∫ x, f i x ∂μH = c₀ :=
    mul_right_cancel₀ hΔ ((hfint i).trans (hfint ⟨0, hd⟩).symm)
  have hc0 : c₀ ≠ 0 := by
    intro h0
    apply ha₀
    rw [← hfint ⟨0, hd⟩, ← hc₀, h0, zero_mul]
  -- the trace of `τ` on `∑ i, f i`
  have hsum (x : GeneralLinear m E) :
      (∑ i, f i : SchwartzBruhat (GeneralLinear m E)) x = ∑ i, f i x := by
    simp only [Submodule.coe_sum, Finset.sum_apply]
  have hs0 (x : GeneralLinear m E) : s 0 x = x := by
    change entrywiseAut (σ₀ ^ 0) m x = x
    rw [pow_zero, entrywiseAut_one_apply]
  have htr : Character.distribution μH τ hτ.isAdmissible (∑ i, f i) = c₀ * S δ := by
    rw [(hΘ μH).2]
    have hpt (x : GeneralLinear m E) :
        (∑ i, f i : SchwartzBruhat (GeneralLinear m E)) x * Θ x =
          ∑ i, f i x * Θ (s i δ) := by
      rw [hsum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hx : f i x = 0
      · simp [hx]
      · have hxU := interior_subset (hfU i (Function.mem_support.2 hx))
        have h : Θ (s 0 x) = Θ (s 0 (s i δ)) := hxU.2 ⟨0, hd⟩
        rw [hs0, hs0] at h
        exact congrArg (f i x * ·) h
    simp_rw [hpt]
    rw [integral_finsetSum _ fun i _ => (hfi i).mul_const _]
    simp_rw [integral_mul_const, hfc]
    rw [← Finset.mul_sum]
  -- the character identity of the `κ`-lift
  refine ⟨φ, fun g hg => hφU (Function.mem_support.2 hg), ?_⟩
  rw [hlift.2.2 μG μH φ (∑ i, f i) hφreg hfreg hmatch, htr]
  exact mul_ne_zero hlift.1 (mul_ne_zero hc0 hδS)

end Langlands.BaseChange
