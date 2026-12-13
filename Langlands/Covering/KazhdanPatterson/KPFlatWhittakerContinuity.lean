import Langlands.Covering.KazhdanPatterson.BorelWhittakerSpan
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatHolomorphy
import Langlands.Covering.KazhdanPatterson.KPEisensteinSeriesBasicProperties

/-! # Holomorphy of the Eisenstein Whittaker coefficient in the convergence region -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Metric NumberField Set
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open NormalizedTwoCocycle.Extension (projection)

universe u w

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {n : ℕ} [NeZero n] {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

/-- In the range of convergence the Whittaker coefficient of the Eisenstein series of a
flat family is holomorphic in the deformation parameter. -/
theorem differentiableOn_borelWhittakerCoefficient_kpEisensteinSeries_flatBorelFamily
    {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (g : D.cocycle.Extension) :
    letI := D.adelicTopology
    DifferentiableOn ℂ (fun ν =>
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
        (kpEisensteinSeries D σ (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν)) g)
      (kpEisensteinConvergenceSet l) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let H (ν : Fin r → ℂ) := kpEisensteinSeries D σ (flatBorelFamily p f ν)
  let W := kpEisensteinConvergenceSet l
  obtain ⟨L, hL, hLU, hLrat⟩ := exists_continuous_compatibleBorelLift D hOpen hπ hA σ hσ
  obtain ⟨μ, hμ⟩ := exists_isCovolumeOneAdeleHaar K
  have hsection (ν : Fin r → ℂ) := flatBorelFamily_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf ν
  have hinv (ν : Fin r → ℂ) (hν : ν ∈ W) :
      H ν ∈ continuousRationalInvariantFunctions σ :=
    ⟨kpEisensteinSeries_continuous D σ c hOpen hπ hA hσ (hsection ν)
      (hasSummableBorelMajorants_flatBorelFamily D c hOpen hπ hA σ hσ hω hl hf hν),
      kpEisensteinSeries_isRationalInvariant D σ c hOpen hπ hA hσ (hsection ν)⟩
  have hpoint (g' : D.cocycle.Extension) : DifferentiableOn ℂ (fun ν => H ν g') W :=
    differentiableOn_kpEisensteinSeries_flatBorelFamily D c hOpen hπ hA σ hσ hω hl hf
      (isFlatBorelFamily_flatBorelFamily p f) g'
  intro ν₀ hν₀
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp (isOpen_kpEisensteinConvergenceSet l) ν₀ hν₀
  have hδ : 0 < R / 2 := by positivity
  have hsub : ball ν₀ (R / 2) ⊆ W := (ball_subset_ball (by linarith)).trans hball
  have hvert (x : Fin r → Bool) : borelBoxVertex ν₀ (R / 2) x ∈ W :=
    hball (mem_ball.mpr ((dist_borelBoxVertex_le ν₀ hδ.le x).trans_lt (by linarith)))
  have hbounded (C : Set D.cocycle.Extension) (hC : IsCompact C) :
      ∃ M : ℝ, ∀ ν ∈ ball ν₀ (R / 2), ∀ g' ∈ C, ‖H ν g'‖ ≤ M := by
    choose b hb hbound using fun x => hasSummableBorelMajorants_flatBorelFamily D c hOpen hπ hA σ hσ
      hω hl hf (hvert x) C hC
    have hs : Summable (fun γ => ∑ x : Fin r → Bool, b x γ) := summable_sum fun x _ => hb x
    refine ⟨∑' γ, ∑ x : Fin r → Bool, b x γ, fun ν hν g' hg' => ?_⟩
    exact tsum_of_norm_bounded hs.hasSum fun γ =>
      (norm_flatBorelFamily_le_sum_vertices p f ν₀ (abs_re_sub_le_of_mem_ball hν) _).trans
        (Finset.sum_le_sum fun x _ => hbound x γ g' hg')
  have hdom := differentiableOn_borelWhittakerDomainIntegral L hL ψ hψ μ hμ
    (W := ball ν₀ (R / 2)) (S := ball ν₀ (R / 2)) isOpen_ball
    (fun g' => (hpoint g').mono hsub) hbounded
    (fun ν hν => (hinv ν (hsub hν)).1)
    (by rw [inter_self]; exact subset_closure) g
  have hnhds := ball_mem_nhds ν₀ hδ
  have hdiff := ((hdom _ (mem_ball_self hδ)).differentiableAt hnhds).congr_of_eventuallyEq
    (Filter.eventually_of_mem hnhds fun ν hν =>
      borelWhittakerCoefficient_eq_borelWhittakerDomainIntegral U L hL hLU hLrat ψ hψ hψK
        (hinv ν (hsub hν)) μ hμ g)
  exact hdiff.differentiableWithinAt

end Langlands.KazhdanPatterson
