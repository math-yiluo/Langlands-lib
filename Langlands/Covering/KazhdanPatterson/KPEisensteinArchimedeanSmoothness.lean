import Langlands.Covering.GenuineArchimedeanSeries
import Langlands.Covering.KazhdanPatterson.KPEisensteinDerivativeSeriesBounds

/-! # Archimedean smoothness and differentiation of the Kazhdan–Patterson series -/

noncomputable section

set_option autoImplicit false

universe u w

namespace Langlands.KazhdanPatterson

open Filter Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open NumberField
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)

/-- The Eisenstein series is archimedean smooth, and differentiation acts on
the inducing section inside the series. -/
def HasKPEisensteinSeriesDifferentialLaw
    [∀ v, TopologicalSpace (D.localCocycle v).Extension] (f : D.cocycle.Extension → ℂ) : Prop :=
  letI := D.adelicTopology
  let p := kpNumberFieldAdelicProjection D
  IsArchimedeanSmooth p (kpEisensteinSeries D σ f) ∧
    ∀ X : ArchimedeanGL.EnvelopingAlgebra K r,
      envelopingDerivative p X (kpEisensteinSeries D σ f) =
        kpEisensteinSeries D σ (envelopingDerivative p X f)

variable (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {f : D.cocycle.Extension → ℂ}

/-- In the strict chamber, every archimedean derivative of the series is the
series of the corresponding derivative of the inducing section. -/
theorem kpEisensteinSeries_hasDifferentialLaw {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hdom : IsKPEisensteinDominant l) (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω) :
    HasKPEisensteinSeriesDifferentialLaw D σ f := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let T (q : RationalParabolicCosets K (BlockShape.singletons r)) (e : D.cocycle.Extension) :=
    f (σ (Quotient.out q) * e)
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  have hsm := ((mem_borelInducedFunctions p U _ _ ω f).mp (Submodule.mem_inf.mp hf).1).2.1
  have hslices (q : RationalParabolicCosets K (BlockShape.singletons r)) (e : D.cocycle.Extension) :
      ∃ h : ArchimedeanGL.SmoothFunctions K r, IsArchimedeanSlice p f (σ (Quotient.out q) * e) h.val ∧
        IsArchimedeanSlice p (T q) e h.val := by
    obtain ⟨h, hh⟩ := hsm (σ (Quotient.out q) * e)
    refine ⟨h, hh, ?_⟩
    filter_upwards [hh] with y hy a ha
    exact (by simpa only [T, mul_assoc] using hy a ha)
  have hs (q : RationalParabolicCosets K (BlockShape.singletons r)) : IsArchimedeanSmooth p (T q) :=
    fun e => ⟨(hslices q e).choose, (hslices q e).choose_spec.2⟩
  have hterm (X : ArchimedeanGL.EnvelopingAlgebra K r)
      (q : RationalParabolicCosets K (BlockShape.singletons r)) (e : D.cocycle.Extension) :
      envelopingDerivative p X (T q) e = envelopingDerivative p X f (σ (Quotient.out q) * e) := by
    obtain ⟨h, hh, hT⟩ := hslices q e
    rw [envelopingDerivative_eq_of_slice hp.isOpenMap X hT,
      envelopingDerivative_eq_of_slice hp.isOpenMap X hh]
  have hb (X : ArchimedeanGL.EnvelopingAlgebra K r) (C : Set D.cocycle.Extension) (hC : IsCompact C) :
      ∃ b : RationalParabolicCosets K (BlockShape.singletons r) → ℝ, Summable b ∧
        ∀ q e, e ∈ C → ‖envelopingDerivative p X (T q) e‖ ≤ b q := by
    have hf' := kpEisensteinSections_envelopingDerivative D σ c hOpen hπ hA hσ X hf
    obtain ⟨b, hb, hmajor⟩ := exists_kpEisensteinSummableMajorant_of_sphericalBound D hOpen hπ σ hσ hdom
      (kpEisensteinSection_exists_norm_le_iwasawaWeight D hA hOpen hπ c σ hσ hω hl hf') C hC
    exact ⟨b, hb, fun q e he => (hterm X q e).symm ▸ hmajor q e he⟩
  obtain ⟨hsmSum, hDiff⟩ := archimedeanSmooth_tsum_envelopingDerivative T hp hs hb
  change IsArchimedeanSmooth p (fun e => ∑' q, T q e) ∧ _
  refine ⟨hsmSum, fun X => ?_⟩
  funext e
  rw [show envelopingDerivative p X (kpEisensteinSeries D σ f) =
    fun e => ∑' q, envelopingDerivative p X (T q) e from hDiff X]
  exact tsum_congr fun q => hterm X q e

/-- The Kazhdan–Patterson series has uniform moderate growth in the strict
absolute convergence chamber. -/
theorem kpEisensteinSeries_hasUniformModerateGrowth {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hdom : IsKPEisensteinDominant l) (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω) :
    letI := D.adelicTopology
    HasUniformModerateGrowth (kpNumberFieldAdelicProjection D) (kpEisensteinSeries D σ f) := by
  let := D.adelicTopology
  have hd := (kpEisensteinSeries_hasDifferentialLaw D σ c hOpen hπ hA hσ hω hl hdom hf).2
  obtain ⟨d, hg⟩ := kpEisensteinSeries_hasDerivativeSeriesGrowth D σ c hOpen hπ hA hσ hω hl hdom hf
  refine ⟨d, fun X => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hg X
  exact ⟨C, hC, fun e => by rw [hd X]; exact hbound e⟩

end Langlands.KazhdanPatterson
