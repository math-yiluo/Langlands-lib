import Langlands.Covering.KazhdanPatterson.KPRankTwoTruncatedMass
import Langlands.Global.AdelicNormOneDifferentialRestriction
import Langlands.Global.AdelicRightConvolutionEnveloping

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj ContDiff ENNReal Pointwise
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.ArthurParabolicSpaces
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.AdelicSiegelFactors
  Langlands.Global.ArthurTruncation Langlands.Global.RepresentationGrowth

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d e N : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (atlas : NormOneLieAtlas F G hsmooth e)
  (hc : AdelicDifferentialCommutator F G hsmooth)
  (rho : MatrixRepresentation G (Fin N))
variable [IsAffine G.X.left]
open Langlands.Global.InfiniteAdelicGroupPoints
set_option backward.isDefEq.respectTransparency false
local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "Af" => FiniteAdelicGroupPoints F G
local notation "Γ" => rationalSubgroup F G
local notation "H" => adelicSourceNorm F G rho
local notation "R" => rightConvolution F G
local notation "S" => FinitePlotSmoothRationalFunctions F G
variable {Ω : Type} [MeasurableSpace Ω] (m : Measure Ω) (φ : Ω → AdelicGroupPoints F G → ℂ)

/-- Polynomial spectral norm control for convolution kernels supported in a given set. -/
def ConvolutionGrowth (D : Set A) : Prop :=
  (∀ o, Continuous (φ o)) ∧ (∀ o, ∀ δ ∈ Γ, ∀ g, φ o (δ * g) = φ o g) ∧
  ∃ n : ℕ, 0 < n ∧ ∀ k : A → ℂ, IsAdelicTestFunction F G k → tsupport k ⊆ D →
    Measurable (fun z : Ω × A₁ => R k (φ z.1) z.2) ∧
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ y : A₁, ENNReal.ofReal (H y ^ (-(n : ℝ))) *
      squareMass m (fun o => ENNReal.ofReal ‖R k (φ o) y‖) ≤ B

variable {m φ rho}
include hc in
theorem ConvolutionGrowth.spectralGrowth {D : Set A} (h : ConvolutionGrowth rho m φ D)
    {u : A → ℂ} (hu : IsAdelicTestFunction F G u) (hs : tsupport u ⊆ D) :
    SpectralGrowth atlas rho m (fun o => R u (φ o)) := by
  obtain ⟨hcont, hi, n, hn, hd⟩ := h
  have hm (o) := (hcont o).measurable
  have hl (o) := (hcont o).locallyIntegrable («μ» := Measure.haar)
  have hinv (o) : ∀ δ ∈ Γ, ∀ x, R u (φ o) (δ * x) = R u (φ o) x := by
    intro δ hδ x
    simp only [rightConvolution, mul_assoc, hi o δ hδ]
  obtain ⟨L, ho, hL⟩ := hu.2.2
  obtain ⟨K, hK⟩ := FiniteAdelicGroupPoints.exists_isCompact_openSubgroup F G
  let U := K.toSubgroup ⊓ L
  have hUc : IsCompact (U : Set Af) := hK.inter_right (L.isClosed_of_isOpen ho)
  have hUo : IsOpen (U : Set Af) := K.isOpen.inter ho
  have hfixed (o) (l : U) (x : A) : R u (φ o) (x * ofFinite F G l) = R u (φ o) x := by
    rw [rightConvolution_eq_integral_leftKernel, rightConvolution_eq_integral_leftKernel]
    simp only [mul_inv_rev, ← map_inv, mul_assoc, hL _ (L.inv_mem l.property.2)]
  have hsm (o) := (adelicRightConvolutionDifferentiation F G d hsmooth u (φ o) hu (hm o) (hl o)).2.1
  let v (o : Ω) : ContinuousRationalFunctions F G :=
    ⟨⟨R u (φ o), fun r x => hinv o _ ⟨r, rfl⟩ x⟩, (hsm o).1⟩
  have hv (o) : v o ∈ levelSubmodule F G U := by
    intro l
    apply Subtype.ext
    apply Subtype.ext
    exact funext (hfixed o l)
  let w (o : Ω) : S := ⟨v o, (mem_infinitePlotSmoothSubrepresentation F G (v o)).mpr
    (hsm o).2.1, ⟨⟨U, hUo⟩, hv o⟩⟩
  refine ⟨hinv, (hd u hu hs).1, ⟨U, hUc, hUo, fun o =>
    isNormOneCr_evaluate_of_level atlas (w o) hUc (hv o)⟩, n, hn, fun X => ?_⟩
  obtain ⟨a, ha⟩ := exists_normOneDifferential_eq_envelopingRestriction atlas hc X
  obtain ⟨k, hk, hk', he⟩ := adelicRightConvolutionEnveloping hsmooth hc a u hu
  have heq (y : A₁) (o : Ω) :
      ‖normOneDifferential atlas X (fun z => R u (φ o) z) y‖ = ‖R k (φ o) y‖ := by
    refine (ha (w o) y).trans (congrArg norm ?_)
    let : AddCommGroup S := Module.addCommMonoidToAddCommGroup ℂ
    have eq := finitePlotSmoothSlice_envelopingAction F G hsmooth hc a (finite F G y) (w o)
    have h1 := congrArg (fun s : InfinitePlotSmoothFunctions F G => s.val (infinite F G y)) eq
    have h2 := congrArg (fun s : InfinitePlotSmoothFunctions F G => s.val (infinite F G y))
      (he (φ o) (hm o) (hl o) (finite F G y))
    have h3 := h1.trans h2
    change evaluate F G (adelicEnvelopingAction F G hsmooth hc a (w o)).val
      (pair F G (infinite F G y) (finite F G y)) = R k (φ o) (pair F G (infinite F G y) (finite F G y)) at h3
    rw [pair_projections] at h3
    exact h3
  obtain ⟨mk, hb⟩ := hd k hk (hk'.trans hs)
  simp only [heq]
  exact ⟨fun y => (mk.comp measurable_prodMk_right).norm.ennreal_ofReal, hb⟩

end Langlands.KazhdanPatterson.RankTwoMoments
