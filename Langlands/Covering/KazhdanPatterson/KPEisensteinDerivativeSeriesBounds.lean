import Langlands.Covering.GenuineEnvelopingDerivatives
import Langlands.Covering.KazhdanPatterson.KPEisensteinAbsoluteConvergenceProof
import Langlands.Global.AdelicGLIwasawaHeightBound

/-! # Bounds for the series of enveloping derivatives of inducing sections -/

noncomputable section

set_option autoImplicit false

universe u w

namespace Langlands.KazhdanPatterson

open Filter Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight
open NumberField
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)

/-- The sums obtained by applying each enveloping operator to the inducing
section satisfy bounds with a single matrix-height exponent. -/
def HasKPEisensteinDerivativeSeriesGrowth
    [∀ v, TopologicalSpace (D.localCocycle v).Extension] (f : D.cocycle.Extension → ℂ) : Prop :=
  letI := D.adelicTopology
  ∃ d : ℕ, ∀ X : ArchimedeanGL.EnvelopingAlgebra K r, ∃ C : ℝ, 0 ≤ C ∧
    ∀ e, ‖kpEisensteinSeries D σ (envelopingDerivative (kpNumberFieldAdelicProjection D) X f) e‖ ≤
      C * AdelicMatrixHeight.height K r (kpNumberFieldAdelicProjection D e) ^ d

variable (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {f : D.cocycle.Extension → ℂ}

/-- Every enveloping derivative of an inducing section belongs to the same
space of inducing sections. -/
theorem kpEisensteinSections_envelopingDerivative (X : ArchimedeanGL.EnvelopingAlgebra K r)
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω) :
    letI := D.adelicTopology
    envelopingDerivative (kpNumberFieldAdelicProjection D) X f ∈
      kpEisensteinSections D c σ hOpen hπ hA hσ ω := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let f' := envelopingDerivative p X f
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  obtain ⟨hind, hrat⟩ := Submodule.mem_inf.mp hf
  obtain ⟨_, hsm, hlev, htor, hunip⟩ := (mem_borelInducedFunctions p U _ _ ω f).mp hind
  have hrat := (mem_rationalTorusInvariantFunctions σ f).mp hrat
  have hs' := hsm.envelopingDerivative hp.isOpenMap X
  have hl' := hlev.envelopingDerivative hp hsm X
  change f' ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω
  refine Submodule.mem_inf.mpr ⟨(mem_borelInducedFunctions p U _ _ ω f').mpr
    ⟨continuous_of_archimedeanSmooth_of_hasFiniteLevel hp hs' hl', hs', hl', ?_, ?_⟩,
    (mem_rationalTorusInvariantFunctions σ f').mpr ?_⟩
  · intro m e
    exact envelopingDerivative_left_mul hp.isOpenMap hsm X _ _ (htor m) e
  · intro a b hab x e
    simpa only [one_mul] using envelopingDerivative_left_mul hp.isOpenMap hsm X (U.lift hab x) 1
      (fun z => by rw [one_mul]; exact hunip hab x z) e
  · intro t e
    simpa only [one_mul] using envelopingDerivative_left_mul hp.isOpenMap hsm X
      (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t)) 1
      (fun z => by rw [one_mul]; exact hrat t z) e

/-- The sums for all differential operators have the same polynomial height
exponent in the absolute convergence chamber. -/
theorem kpEisensteinSeries_hasDerivativeSeriesGrowth {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hdom : IsKPEisensteinDominant l) (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω) :
    HasKPEisensteinDerivativeSeriesGrowth D σ f := by
  let := D.adelicTopology
  let p := kpNumberFieldAdelicProjection D
  let s (j : Fin r) := l j + borelRho r j
  let W (q : RationalParabolicCosets K (BlockShape.singletons r)) :=
    iwasawaWeight K r s (AdelicGL.rational K r (Quotient.out q))
  have hW : Summable W := adelicBorelWeight_summable K r l hdom
  have hWnonneg (q : RationalParabolicCosets K (BlockShape.singletons r)) : 0 ≤ W q :=
    (iwasawaWeight_pos K r s _).le
  obtain ⟨d, M, hM, htrans⟩ := exists_iwasawaWeight_mul_le_height_pow K r s
  refine ⟨d, ?_⟩
  intro X
  let f' := envelopingDerivative p X f
  have hf' : f' ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω :=
    kpEisensteinSections_envelopingDerivative D σ c hOpen hπ hA hσ X hf
  obtain ⟨N, hN, hbound⟩ := kpEisensteinSection_exists_norm_le_iwasawaWeight
    D hA hOpen hπ c σ hσ hω hl hf'
  refine ⟨N * M * (∑' q, W q),
    mul_nonneg (mul_nonneg hN.le hM.le) (tsum_nonneg hWnonneg), ?_⟩
  intro e
  let H := AdelicMatrixHeight.height K r (p e) ^ d
  let T (q : RationalParabolicCosets K (BlockShape.singletons r)) := f' (σ (Quotient.out q) * e)
  have hT (q : RationalParabolicCosets K (BlockShape.singletons r)) : ‖T q‖ ≤ (N * M * H) * W q := by
    have heq : p (σ (Quotient.out q) * e) = AdelicGL.rational K r (Quotient.out q) * p e := by
      rw [map_mul]
      exact congrArg (· * p e) (hσ (Quotient.out q))
    calc
      _ ≤ N * iwasawaWeight K r s (p (σ (Quotient.out q) * e)) := hbound _
      _ ≤ N * (M * W q * H) := by
        rw [heq]
        exact mul_le_mul_of_nonneg_left (htrans _ _) hN.le
      _ = _ := by ring
  have hS := hW.mul_left (N * M * H)
  have htsum := hS.of_nonneg_of_le (fun q => norm_nonneg (T q)) hT
  calc
    ‖∑' q, T q‖ ≤ ∑' q, ‖T q‖ := norm_tsum_le_tsum_norm htsum
    _ ≤ ∑' q, (N * M * H) * W q := htsum.tsum_le_tsum hT hS
    _ = _ := by rw [tsum_mul_left]; ring

end Langlands.KazhdanPatterson
