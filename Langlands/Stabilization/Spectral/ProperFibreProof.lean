import Langlands.Stabilization.Spectral.ProperFibre
import Langlands.Global.FiniteAdelicGroupCompactOpen
import Langlands.Global.AdelicIntertwiningNormalizedLevi

/-! # Fourier inversion for the induced operators on the slice -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Endoscopy.RationalPullback Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis

namespace Langlands.Stabilization.Spectral

universe u w z

private theorem compactFixer {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {f : AdelicGroupPoints F G → ℂ} (ht : IsAdelicTestFunction F G f) :
    ∃ C : OpenSubgroup (FiniteAdelicGroupPoints F G),
      IsCompact (C : Set (FiniteAdelicGroupPoints F G)) ∧
      ∀ k ∈ C.toSubgroup.map (ofFinite F G).toMonoidHom, ∀ g, f (k * g) = f g := by
  obtain ⟨U, hU, hfix⟩ := ht.2.2
  let C := (⟨U, hU⟩ : OpenSubgroup _) ⊓ FiniteAdelicGroupPoints.compactOpenSubgroup F G
  refine ⟨C, (FiniteAdelicGroupPoints.isCompact_compactOpenSubgroup F G).of_isClosed_subset
    C.isClosed (fun _ hx => hx.2), ?_⟩
  rintro _ ⟨k, hk, rfl⟩ g
  exact hfix k hk.1 g

set_option maxHeartbeats 1200000 in
private theorem oneFibre (H : SliceInputs.{u,w,z})
    {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
    {hsmooth : SmoothOfRelativeDimension d G.X.hom} {hG : IsConnectedReductive G}
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {B : Datum hG A} (S : Slice B)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
    (hm : ∀ y, AEStronglyMeasurable (fun g => ρ g y) Measure.haar)
    (hz : ∀ x y, ρ (B.lift x) y = y)
    {J : Type} {W : J → Submodule ℂ E} [∀ j, CompleteSpace (W j)] (j : J) (U : E ≃ₗᵢ[ℂ] E)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsCompact (K : Set (AdelicGroupPoints F G)))
    (v : CompactTest F G) (hv : ∀ k ∈ K, ∀ g, v.val (k * g) = v.val g)
    (hr : S.FourierRegular v.val) (R : EllipticRows.{u,0,0,0} hsmooth B ρ W K)
    (hms : ∀ y, AEStronglyMeasurable (fun g => boundedAction ρ hρ g y) S.measure)
    (hk : Integrable (fun g => B.splitTest v.val (g, 0)) S.measure) :
    let Z := summandCompression (W j) (testOperator S.measure ρ hρ hms
      (fun g => B.splitTest v.val (g, 0)) hk ∘L
      U.toContinuousLinearEquiv.toContinuousLinearMap)
    let T := fun p => summandCompression (W j)
      (testOperator Measure.haar ρ hρ (aestronglyMeasurable_boundedAction Measure.haar hρ hm)
        (B.test v.val p) (B.integrable_test v.integrable p) ∘L
        U.toContinuousLinearEquiv.toContinuousLinearMap)
    IsTraceClass Z ∧ Integrable (fun p => operatorTrace (T p)) ∧
      (∫ p, operatorTrace (T p)) = operatorTrace Z := by
  intro Z T
  have hT := R.traceNormEstimate hρ hm U hK v hv S hz
  have he (p : A) : T p = summandCompression (W j)
      (heightTwistedOperator S.measure hρ (S.orbit hm hz) (S.integrable_splitTest v.integrable) p ∘L
        U.toContinuousLinearEquiv.toContinuousLinearMap) := by
    change summandCompression (W j) (integratedOperator Measure.haar hρ hm
      (B.test v.val p) (B.integrable_test v.integrable p) ∘L
      U.toContinuousLinearEquiv.toContinuousLinearMap) = _
    rw [S.integrated_eq hm hz hρ v.integrable]
  obtain ⟨r, b, _⟩ := exists_hilbertBasis ℂ (W j)
  have : Countable r := countable_of_hilbertBasis b
  have hinput : FourierInput S.measure hρ (S.orbit hm hz) (S.integrable_splitTest v.integrable)
      hr.1 hr.2 (W j) U.toContinuousLinearEquiv.toContinuousLinearMap b := by
    apply H.traceClass H.norms
    · intro p
      dsimp only
      rw [← he]
      exact hT.2.1 j p
    · obtain ⟨_, _, g, hg, _, hle⟩ := hT
      refine ⟨g j, hg j, (hle j).mono fun p hp => ?_⟩
      dsimp only
      rw [← he]
      exact hp r b
  refine ⟨hinput.2.1, ?_⟩
  simp_rw [he]
  exact hinput.integral_trace

set_option maxHeartbeats 2200000 in
/-- Invert the proper traces before summation and apply the relative Weyl count. -/
theorem properFibre : ProperFibreStatement.{u,w,z} := by
  intro H F _ _ G _ _ _ A _ _ _ _ _ D B κ R h S _ _ L hL V labels s hrows f htest hf hk P X
  have hθ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G := by
    obtain ⟨e, he⟩ := R.geometric.1
    intro g hg
    rw [he]
    exact map_mem_canonicalSubgroup e hg
  have hz : ∀ l x y, P.ρP l (B.lift x) y = y := fun l x =>
    (H.induced (R.P l)).2 (R.source h l) _ (B.lift_mem x)
      (B.fixed _ (B.lift_mem x) (B.theta_lift hθ x))
  have htest' : IsAdelicTestFunction F G f ∧ S.FourierRegular f := by
    obtain ⟨a, b, ha, hb, he⟩ := htest
    rw [he]
    have hreg := H.regular H.translate H.level S s.val L hL V a b ha hb
    exact ⟨hreg.2.1, hreg.2.2.2.1⟩
  let v : CompactTest F G := ⟨f, htest'.1⟩
  obtain ⟨C, hC, hfix⟩ := compactFixer htest'.1
  have hcompact : IsCompact (C.toSubgroup.map (ofFinite F G).toMonoidHom :
      Set (AdelicGroupPoints F G)) := hC.image (ofFinite F G).continuous
  have inv (i : R.Pair) : IsTraceClass (X i) ∧
      Integrable (fun p => operatorTrace ((piDisc s.val L V B P hf p).proper i)) ∧
      (∫ p, operatorTrace ((piDisc s.val L V B P hf p).proper i)) = operatorTrace (X i) := by
    obtain ⟨R₁⟩ := (hrows C hC).2 i.1
    let := (H.induced (R.P i.1)).1
    exact oneFibre (W := fun j : labels => selectedSpan ((selected j.val L V B P).selected i.1))
      H S (P.norm_ρP i.1) (P.aestronglyMeasurable i.1) (hz i.1)
      s (P.twistOp i) hcompact v hfix htest'.2 R₁ ((R.source h i.1).measurable S.measure) hk
  refine ⟨inv, ?_⟩
  intro T J hT hJ t
  have he : t = fun p => ∑ i : R.Pair, ((R.levi i.1).coefficient i.2.val : ℂ) *
      operatorTrace ((piDisc s.val L V B P hf p).proper i) := by
    funext p
    exact ((H.identification H.weights H.standard R h s.val L V hf p).2.2.2 T J hT hJ).symm
  rw [he]
  obtain ⟨hi, hint⟩ := integral_weighted_sum
    (fun i : R.Pair => ((R.levi i.1).coefficient i.2.val : ℂ))
    (fun i p => operatorTrace ((piDisc s.val L V B P hf p).proper i))
    (fun i => operatorTrace (X i)) (fun i => (inv i).2.1) (fun i => (inv i).2.2)
  refine ⟨hi, hint, ?_⟩
  intro hw
  rw [hint]
  refine Finset.sum_congr rfl fun i _ => congrArg (· * operatorTrace (X i)) ?_
  have w := H.weights (R.P i.1) B.θ i.2 i.2.val.out (Quotient.out_eq i.2.val)
  rw [w.1, (w.2 hw).2, Complex.ofReal_mul, Complex.ofReal_natCast]
  rfl

end Langlands.Stabilization.Spectral
