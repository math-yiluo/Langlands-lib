import Langlands.Stabilization.Spectral.ArthurSeparation
import Langlands.Stabilization.Spectral.InducedSliceProof
import Langlands.Stabilization.Spectral.CanonicalSliceTransferProof
import Langlands.Stabilization.Spectral.SliceSeparationProof
import Langlands.Stabilization.Spectral.SliceTraceClassProof
import Langlands.Stabilization.Spectral.RestrictedSliceProof
import Langlands.Stabilization.Spectral.CharacterTranslateProof
import Langlands.Stabilization.Spectral.ProperRemainderIdentificationProof
import Langlands.Stabilization.Spectral.ProperCoefficientProof
import Langlands.Stabilization.Spectral.ProperSliceSeparationProof
import Langlands.Stabilization.Spectral.FixedRadiusProof
import Langlands.Stabilization.Spectral.EllipticSeparationProof
import Langlands.Stabilization.Spectral.ProperFibreProof
import Langlands.Stabilization.Spectral.OrdinarySeparationProof
import Langlands.Analysis.TraceNormBoundsProof
import Langlands.TraceFormula.TwistedDiscrete.SelectionTranslateEstimateProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedTransferProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardTermsProof

/-! # Changing to the transported parabolic in the ordinary discrete sum -/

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

open Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe u w z

open Langlands.TraceFormula.L2Factorization Langlands.Analysis Langlands.Endoscopy.RationalPullback
open Langlands.Archimedean

section Change

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
  (s : Label F G hs)
  (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (V : Finset (Langlands.Global.FinitePlace F))

local notation "H" => AdelicGroupPoints F G

omit [IsAffineHom G.X.hom] in
open scoped Manifold ContDiff in
set_option maxHeartbeats 1600000 in
private theorem change_base {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
    (m₀ : Measure H)
    (ρ : Representation ℂ H E) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hm : ∀ x, AEStronglyMeasurable (fun g => boundedAction ρ hρ g x) m₀)
    (ρ' : Representation ℂ H E') (hρ' : ∀ g x, ‖ρ' g x‖ = ‖x‖)
    (hm' : ∀ x, AEStronglyMeasurable (fun g => boundedAction ρ' hρ' g x) m₀)
    (T : E ≃ₗᵢ[ℂ] E') (M : E' ≃ₗᵢ[ℂ] E)
    (hT : ∀ g x, ρ' g (T x) = T (ρ g x)) (hM : IsIntertwiner ρ' ρ M)
    (f : H → ℂ) (hf : Integrable f m₀) :
    let X := summandCompression (selectedSpan (s.parts L V ρ hρ))
      (testOperator m₀ ρ hρ hm f hf ∘L (T.trans M).toContinuousLinearEquiv.toContinuousLinearMap)
    let Y := summandCompression (selectedSpan (s.parts L V ρ' hρ'))
      ((M.trans T).toContinuousLinearEquiv.toContinuousLinearMap ∘L testOperator m₀ ρ' hρ' hm' f hf)
    IsTraceClass X → IsTraceClass Y ∧ operatorTrace Y = operatorTrace X := by
  intro X Y hX
  have hA (g : H) (x : E) : M.symm (ρ g x) = ρ' g (M.symm x) := by
    apply M.injective
    rw [M.apply_symm_apply, hM, M.apply_symm_apply]
  have hW (g : H) (x : E') : (M.trans T) (ρ' g x) = ρ' g ((M.trans T) x) := by
    exact (congrArg T (hM g x)).trans (hT g _).symm
  have heq : (M.trans T).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      testOperator m₀ ρ' hρ' hm' f hf = testOperator m₀ ρ' hρ' hm' f hf ∘L
      (M.trans T).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    exact (testOperator_intertwine m₀ ρ' hρ' hm' ρ' hρ' hm' (M.trans T) hW f hf x).symm
  unfold Y
  rw [heq]
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hs
  let := InfiniteAdelicGroupPoints.smoothLieGroup F G hs
  let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  exact weightedTrace_independent_selected 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
    m₀ ρ hρ hm ρ' hρ' hm' T M M T M.symm hA T.symm (fun x => by simp) (fun x => by simp)
    (ofInfinite F G).toMonoidHom s.ν (CanonicalSelectedTrace.outside (G := G) L V)
    (awayPoints F G V) s.c f hf hX

end Change

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]
  {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
  (R : ProperFamily D B κ) (h : ProperInputs.{w}) (S : Slice B)
  (s : Label F G D.hsmooth)
  (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (V : Finset (Langlands.Global.FinitePlace F))

set_option maxHeartbeats 2000000 in
private theorem change_term (hθ : B.θ = MulEquiv.refl _) (hω : B.ω = 1) (ha : B.a = 1)
    {f : AdelicGroupPoints F G → ℂ} (hf : Integrable f S.measure) (i : R.Pair)
    (htr : IsTraceClass (R.fibreOp h S s L V hf i)) :
    IsTraceClass (R.arthurOp h S s L V hf i) ∧
      operatorTrace (R.arthurOp h S s L V hf i) = operatorTrace (R.fibreOp h S s L V hf i) := by
  let P := R.terms h s L V
  have hT (g x) : P.ρQ i g (P.transferOp i x) = P.transferOp i (P.ρP i.1 g x) := by
    have h' := isTwistedTransfer_of_realizes B.θ B.ω _ (P.trivial_ω i.1) i.2.rep B.a
      (P.norm_ρP i.1) (P.norm_ρQ i) (P.RP i.1) (P.RQ i) (P.transferOp i) (P.realizes i) g x
    have had : adjoint B.θ B.a g = g := by simp [adjoint_apply, hθ, ha]
    have homega : (B.ω g : ℂ) = 1 := by simp [hω]
    rw [had, homega, one_smul] at h'
    exact h'
  exact change_base s L V S.measure (P.ρP i.1) (P.norm_ρP i.1)
    ((R.source h i.1).measurable S.measure) (P.ρQ i) (P.norm_ρQ i)
    ((R.target h i).measurable S.measure) (P.transferOp i) (P.intertwiningOp i) hT
    (P.intertwines i) f hf htr

private theorem inputs : SliceInputs.{u,w,z} where
  induced := inducedSlice
  canonical := canonicalSliceTransfer
  separation := sliceSeparation
  traceClass := sliceTraceClass
  norms := traceNormBounds
  regular := restrictedSlice
  translate := characterTranslate
  level := levelSelectedTranslateEstimate
  identification := properRemainderIdentification
  weights := properCoefficient
  standard := standardAtZero

private theorem twist_one {M E : Type} [Group M] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ρ : Representation ℂ M E) : characterTwist ρ 1 = ρ := by
  ext g x
  simp

set_option maxHeartbeats 4000000 in
/-- Conjugate each selected proper term to Arthur's choice of operator order. -/
theorem arthurSeparation : ArthurSeparationStatement.{u,w,z} := by
  intro heights hw
  let h : ProperInputs.{w} := ⟨heights, inducedRealization, inducedTransfer, standardTerms⟩
  refine ⟨h, ?_⟩
  intro F _ _ G _ _ _ A _ _ _ _ _ D e C κ R R₀ R₁ _ _ L hL V K hK pairs J f htest
    label labels s B S P radius
  have counts : CountedDiscreteSpectrum D.hsmooth B.action := by
    rw [Datum.action, show B.ξ = 1 from rfl, twist_one]
    exact R₀
  have induced (l) : CountedDiscreteSpectrum D.hsmooth
      (characterTwist (R.source h l).ρ B.ξ) := by
    rw [show characterTwist (R.source h l).ρ B.ξ = (R.source h l).ρ from twist_one _]
    exact R₁ l
  have hcompact : IsCompact (CanonicalSelectedTrace.outside (G := G) L V :
      Set (AdelicGroupPoints F G)) := by
    rw [← hK]
    exact K.isCompact.image continuous_subtype_val
  have hd : DistinctLabels labels V := by
    apply distinctLabels_of_zero_extension
    rintro ⟨i, a, ha, rfl⟩ x hx
    simp only [label, heckeLabel, awayHeckeValue, dite_eq_right hx]
  have rows : HasEllipticSelection R h labels s L V := by
    intro U hU
    exact ⟨counts.rows B.norm_action B L V hd hcompact hL.2.2 hU,
      fun l => (induced l).rows (P.norm_ρP l) B L V hd hcompact hL.2.2 hU⟩
  obtain ⟨hf, hs, hsum, hd⟩ := ordinarySeparation inputs properSliceSeparation fixedRadius
    ellipticSeparation properFibre hw e C R h L hL V K hK pairs f htest s rows
  refine ⟨hf, hs, hsum, ?_⟩
  intro j
  obtain ⟨ht, he⟩ := hd j
  have hc (t : J) (i : R.Pair) := change_term R h S j.val L V rfl rfl rfl (hs t) i (ht t i)
  have hsums (t : J) : R.arthurSum h S j.val L V (hs t) = R.orbitSum h S j.val L V (hs t) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [(hc t i).2]
  refine ⟨hc, hsums, ?_⟩
  rw [funext hsums]
  exact he

end Langlands.Stabilization.Spectral
