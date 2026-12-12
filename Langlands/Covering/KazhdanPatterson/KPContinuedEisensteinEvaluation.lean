import Langlands.Analysis.IntegrableLinearKernelContinuity
import Langlands.Analysis.Meromorphic.MeromorphicLinearEvaluation
import Langlands.Covering.KazhdanPatterson.KPEisensteinChamberGluing
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Continuous linear evaluation of continued Kazhdan–Patterson Eisenstein series -/

noncomputable section

open Filter MeasureTheory Set
open scoped Manifold

set_option autoImplicit false

universe u w

namespace Langlands.KazhdanPatterson

open Langlands.Analysis Langlands.Analysis.Meromorphic
open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
  (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
  {V : Type*} [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [SequentialSpace V] [BarrelledSpace ℂ V] [BaireSpace V] [MeasurableSpace V] [BorelSpace V]
  (j : V →ₗ[ℂ] D.cocycle.Extension → ℂ)
  (hj : ∀ v, j v ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
  (heval : ∀ x, Continuous (fun v => j v x))

include hω hl hj heval

omit [BaireSpace V] [MeasurableSpace V] [BorelSpace V] in
/-- On the convergence chamber, the scalar evaluation is the integral of a
continuous linear kernel against counting measure on the rational Borel cosets. -/
theorem exists_linearEvaluation_kpEisensteinSeries
    (g : D.cocycle.Extension) {ν : Fin r → ℂ} (hν : ν ∈ kpEisensteinConvergenceSet l) :
    ∃ L : V →L[ℂ] ℂ, ∀ v,
      L v = kpEisensteinSeries D σ (flatBorelFamily (kpNumberFieldAdelicProjection D) (j v) ν) g := by
  let := D.adelicTopology
  let Q := RationalParabolicCosets K (BlockShape.singletons r)
  let : MeasurableSpace Q := ⊤
  let : MeasurableSingletonClass Q := ⟨fun _ => trivial⟩
  let : Countable Q := inferInstanceAs (Countable (RationalParabolicCosets K (BlockShape.singletons r)))
  let p := kpNumberFieldAdelicProjection D
  let x (γ : Q) := σ (Quotient.out γ) * g
  let ev (a : D.cocycle.Extension) : V →L[ℂ] ℂ := ⟨(LinearMap.proj a).comp j, heval a⟩
  let kernel (γ : Q) : V →L[ℂ] ℂ :=
    borelHeightCharacter ν (exists_isBorelIwasawaDiagonal (p (x γ))).choose • ev (x γ)
  have hint (v : V) : Integrable (fun γ => kernel γ v) Measure.count := by
    obtain ⟨b, hb, hbound⟩ := hasSummableBorelMajorants_flatBorelFamily D c hOpen hπ hA σ hσ
      hω hl (hj v) hν {g} isCompact_singleton
    exact integrable_count_iff.mpr (hb.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun γ => hbound γ g (mem_singleton g)))
  obtain ⟨J, hJ⟩ := (integrableLinearKernelContinuity Measure.count kernel hint).2
  refine ⟨J, fun v => ?_⟩
  rw [hJ, integral_countable (hint v)]
  simp only [count_real_singleton, one_smul]
  rfl

/-- Evaluating a scalar continuation at a fixed group element gives a continuous
linear functional on the section model at each point of the common regular set. -/
def kpContinuedEisensteinEvaluation
    (g : D.cocycle.Extension) {U : Set (Fin r → ℂ)} (F : V → (Fin r → ℂ) → ℂ)
    (hF : ∀ v, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (F v) U)
    (hdom : ∀ ν ∈ kpEisensteinConvergenceSet l, ∀ v,
      F v ν = kpEisensteinSeries D σ (flatBorelFamily (kpNumberFieldAdelicProjection D) (j v) ν) g) :
    {L : U → V →L[ℂ] ℂ // ∀ z v, L z v = F v z} := by
  have hCne : (kpEisensteinConvergenceSet l).Nonempty := by
    obtain ⟨z, hz, _⟩ := exists_mem_kpEisensteinConvergenceSet_isKPRegularParameter l 0
    exact ⟨z, hz⟩
  have hpatch (z : Fin r → ℂ) (hz : z ∈ kpEisensteinConvergenceSet l) :
      ∃ L : V →L[ℂ] ℂ, ∀ v, L v = F v z := by
    obtain ⟨L, hL⟩ :=
      exists_linearEvaluation_kpEisensteinSeries D c hOpen hπ hA σ hσ hω hl j hj heval g hz
    exact ⟨L, fun v => (hL v).trans (hdom z hz v).symm⟩
  exact ⟨fun z => meromorphicLinearEvaluation (isOpen_kpEisensteinConvergenceSet l)
    hCne hF hpatch z z.2, fun z v => rfl⟩

end Langlands.KazhdanPatterson
