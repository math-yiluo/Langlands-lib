import Langlands.Covering.KazhdanPatterson.KPRankTwoLabelledCutoffReductionStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoSignedLocalLiftProof
import Langlands.Covering.KazhdanPatterson.KPOrdinaryComponentDetectionProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrbitalMatchingReductionProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoLabelMatchingReductionProof
import Langlands.Covering.KazhdanPatterson.KPLinearResidualSpeh
import Langlands.Covering.KazhdanPatterson.KPRankTwoDiscreteMomentReductionProof
import Langlands.Covering.KazhdanPatterson.KPDiscreteFiniteComponentProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoLineTrace
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryAction

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open KPTraceCoverData Langlands.Automorphic Langlands.Archimedean
open Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis Langlands.TraceFormula.IsotypicTrace
open Langlands.Covering.CentralCover Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.AdelicGroupPoints Langlands.Automorphic.DiscreteHeckeIsolation
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped Manifold ContDiff Classical
open NormalizedTwoCocycle.Extension (projection inl)
open RankTwoMoments Langlands.TraceFormula.RestrictedTensor

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local irreducible] IsTraceClass leftModulus operatorTrace
  kpFinitePlaceTwistedAdelicEmbedding kpFinitePlaceCoefficientCharacter
open scoped NNReal CategoryTheory.MonObj
open Langlands.Automorphic.GeneralLinearLocalChart
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
open Filter Langlands.Global.RestrictionSplitCentre
open scoped _root_.Topology

private theorem line_sub_of_cutoffs {W : Type} {y : ℕ → ℝ}
    {G O M N : ℕ → List (W × ℕ × ℤ) → ℂ} {T U : List (W × ℕ × ℤ) → ℂ}
    (hy : Tendsto y atTop atTop) (hM : LineAsymptotic atTop y M) (hN : LineAsymptotic atTop y N)
    (he : ∀ l, ∃ c : ℂ, Tendsto (fun i =>
      (G i l + M i l) - (O i l + N i l) - (y i : ℂ) * c) atTop (𝓝 0))
    (hT : ∀ l, Tendsto (fun i => G i l) atTop (𝓝 (T l)))
    (hU : ∀ l, Tendsto (fun i => O i l) atTop (𝓝 (U l))) :
    LineTrace (fun l => T l - U l) := by
  obtain ⟨t, u, ht, hu, h⟩ := compare_of_cutoff hy hT hU hM hN he
  have hh : (fun l => T l - U l) = (fun l => u l - t l) := by
    funext l
    exact sub_eq_sub_iff_add_eq_add.mpr ((h l).trans (add_comm _ _))
  rw [hh]
  exact hu.sub ht

/-- Removing the two cutoffs and detecting the signed finite characters
provides orbital matching for all tuples. -/
theorem kpRankTwoOrbitalMatching_of_labelledCutoff (hmet : KPMetaplecticCorrespondenceStatement)
    (hm : KPRankTwoLabelledCutoffStatement) : KPRankTwoOrbitalMatchingStatement := by
  intro K _ _ _ n _ hζ C Γ ν hν hfin hne Y hY Ω hΩ htr hcY E _ _ _ _ _
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  refine (hm K n hζ C ν hν hne Y hY Ω hΩ htr hcY E).elim fun V₀ h => ⟨V₀, ?_⟩
  intro V hV W σ₀ hv hfix G S tg htg t₂ sc ms bs μw hμw F ϖ q j hc U hU f π t B hy hB ho hs
  refine (h V hV hv hfix μw B hy hB ho hs).elim fun d hd => ⟨d, hd.1, ?_⟩
  intro B' R ρ σ U₀ ιv τ G₀ D hD
  let : ∀ v, TopologicalSpace (G₀ v) := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (G₀ v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G₀ v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G₀ v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G₀ v) := fun v => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (HeightOneSpectrum.adicAbv K v.val).Completion 2
    exact (D v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G₀ v) := fun _ => borel _
  have : ∀ v, BorelSpace (G₀ v) := fun _ => ⟨rfl⟩
  have : ∀ v, SecondCountableTopology (G₀ v) := fun v => localSplit_secondCountableTopology _ (D v)
  intro μv hμ hn hc₀ hσ _ _ m _ Test Z e Tests htc H π₀
  refine (hd.2 D hD μv hn hc₀ hσ m htc).elim fun i h => h.elim fun hi hmatch => ⟨i, hi, ?_⟩
  let Fv := fun p : Global.FinitePlace K => (HeightOneSpectrum.adicAbv K p).Completion
  let G₁ := fun v : V => GeneralLinear 2 (Fv v.val)
  let : ∀ p, MeasurableSpace (GeneralLinear 2 (Fv p)) := fun _ => borel _
  have : ∀ p, BorelSpace (GeneralLinear 2 (Fv p)) := fun _ => ⟨rfl⟩
  let m₀ := fun v : V => kpLinearCompletionHaar i hi 1 v.val
  have : ∀ v, (m₀ v).IsHaarMeasure := fun v =>
    (kpLinearCompletionChart v.val (i v.val) (hi v.val).1 (hi v.val).2 1).isHaarMeasure_map
      (localHaar K 1 v.val)
  intro m₁ j₀ R₀ T Match r hr U₁
  refine (hmatch r hr).elim fun A h => h.elim fun L hL =>
    ⟨A, L, hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, ?_, ?_⟩
  · intro a s k g hmg
    obtain ⟨y, I, J, hI, hJ, M, N, hy, hi', hj', hM, hN, he⟩ := hL.2.2.2.2.1 a s k g hmg
    have ht : IsTraceClass (ordinaryDiscrete (K := K) (U₁ g ∘L L a s)) := by
      have htg := (hL.2.2.2.1 a s).2.2 g
      unfold U₁ ordinaryDiscrete
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
      exact isTraceClass_smul _ _ htg
    refine line_sub_of_cutoffs (T := t (Z a s k.val))
      (U := fun l => operatorTrace (ordinaryDiscrete (K := K)
        (ordinaryWordOperator (K := K) V l * (U₁ g ∘L L a s))))
      (G := fun i l => tameScale q l * operatorTrace (quotientL2Indicator (hI i) ∘L
        kpDiscreteWordOperator (G := G) hν μw j hc U hU f (tameLetters l) ∘L Z a s k.val))
      (O := fun i l => ordinaryCutoffTrace (K := K)
        (ordinaryWordOperator (K := K) V l * (U₁ g ∘L L a s)) (hJ i)) hy hM hN he ?_ ?_
    · intro l
      apply Tendsto.const_mul
      exact kpIndicator_trace_tendsto hI hi' _ (isTraceClass_postcomp _ _ (htc a s k))
    · intro l
      exact ordinaryCutoffTrace_tendsto (K := K) _
        (discrete_word_traceClass (K := K) (V := V) _ ht l) hJ hj'
  intro P hPA hsp hpos
  refine (kpOrdinaryComponentDetection K V i hi m₀ A P hPA (hL.1 P hPA)).elim fun N h =>
    h.elim fun aN h => h.elim fun mN h => h.elim fun ξ h => h.elim fun hξ h => ?_
  refine h.2.2.elim fun f₀ hw => ?_
  refine (hL.2.2.2.2.2 P hPA hsp hpos N ξ hξ h.1 h.2.1 f₀ hw.1).elim fun b hb =>
    hb.elim fun u hu => hu.elim fun Q hQ => ?_
  obtain ⟨a, s, k, g, hmg, hpos⟩ := hpos
  let c := kpOrbitalWordScale V n r 1
  have ht := hL.2.2.2.1 a s
  have htc' (g' : ∀ v, SchwartzBruhat (G₁ v)) :
      IsTraceClass (ordinaryDiscrete (K := K) (T g' ∘L (c • L a s))) := by
    unfold ordinaryDiscrete
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    exact isTraceClass_smul c _ (ht.2.2 g')
  have hne' : kpDiscreteTraceWeight A (T g ∘L (c • L a s)) P ≠ 0 := by
    rw [ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.smul_comp]
    intro he
    rw [show kpDiscreteTraceWeight A (U₁ g ∘L L a s) P = 0 from he, Complex.zero_re] at hpos
    exact (lt_irrefl _) hpos
  have hnz := (hw.2 (c • L a s) (fun v x => (ht.2.1 v x).smul_left c) htc' g).2 hne'
  have lift (v : V) : ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M)
      (δ : Representation ℂ (G₀ v) M) (_ : IsAdmissible δ)
      (N' : Type) (_ : AddCommGroup N') (_ : Module ℂ N')
      (ξ' : Representation ℂ (G₁ v) N') (hξ' : IsAdmissible ξ') (w : ℂ),
      IsKPCharacterLift (kpFinitePlace_natCast_ne_zero (n := n) v.val)
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle (r := 2) hζ v.val 0 C.hc C.ρ)
        (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.val) 0 (D v)
        (kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property) δ ξ' ∧
      ‖w‖ = 1 ∧ ∀ (k' : SchwartzBruhat (G₀ v)) (g' : SchwartzBruhat (G₁ v)),
        (∀ u x, k' (inl (τ v) u * x) = (e v u : ℂ)⁻¹ * k' x) →
        KPLinearOrbitalMatch (r := 1) (D v) g' k' →
        Character.distribution (m₀ v) (ξ v) (hξ v) g' = w * Character.distribution (m₀ v) ξ' hξ' g' := by
    have : CharZero (Fv v.val) := charZero_of_injective_algebraMap (algebraMap K _).injective
    have key := kpRankTwoSignedLocalLift hmet (Fv v.val) n
      (primitiveRoots_finitePlaceCompletion_nonempty hζ v.val) (kpFinitePlace_natCast_ne_zero v.val)
      (kpFinitePlace_rootsOfUnity_pow v.val) (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.val)
      (.inr rfl) (C.hc (.inl v.val)) (kpFinitePlaceKernelCharacter hζ v.val C.ρ)
      (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v.val C.ρ C.hcoeff) (D v)
      (kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property) (m₀ v)
      (N v) (ξ v) (h.1 v) (hξ v) ⟨k.val v, g v, k.property v, hmg v, hnz v⟩
    obtain ⟨Bv, N', aN', mN', ξ', hξ', w, hl, hs', hw'⟩ := key
    exact ⟨Bv.obj.obj.V, Bv.obj.obj.hV1, Bv.obj.obj.hV2, Bv.obj.obj.ρ, hl.2.2.2.choose, N', aN', mN', ξ', hξ', w,
      hl, by rcases hs' with rfl | rfl <;> simp, hw'⟩
  choose M aM mM δ hδ N' aN' mN' ξ' hξ' w hl hphase using lift
  exact ⟨b, u, Q, M, aM, mM, δ, hδ, N, aN, mN, ξ, hξ, N', aN', mN', ξ', hξ', w,
    hQ.1, hQ.2.1, hl, h.1, hphase, h.2.1, f₀, hw.1, hQ.2.2⟩

/-- Conditional discrete trace comparison starting from labelled cutoffs. -/
theorem kpRankTwoLabelledCutoffReduction : KPRankTwoLabelledCutoffReductionStatement := by
  intro hspeh hmet hcut
  exact kpRankTwoDiscreteMomentReduction kpDiscreteFiniteComponent
    (kpRankTwoLabelMatchingReduction (kpRankTwoLocalResidual_of_speh hspeh)
      (kpRankTwoOrbitalMatchingReduction (kpRankTwoOrbitalMatching_of_labelledCutoff hmet hcut)))

end Langlands.KazhdanPatterson
