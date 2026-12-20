import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularCutoffReductionStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularMatchingReductionProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoRestrictedCutoffReductionProof
import Langlands.Covering.KazhdanPatterson.KPArchMatchedCharacterProof
import Langlands.Covering.KazhdanPatterson.KPArchRegularGraphProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoSignedLocalLiftProof
import Langlands.Covering.KazhdanPatterson.KPOrdinaryComponentDetectionProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrbitalMatchingReductionProof
import Langlands.Covering.KazhdanPatterson.KPLinearResidualSpeh
import Langlands.Covering.KazhdanPatterson.KPRankTwoDiscreteMomentReductionProof
import Langlands.Covering.KazhdanPatterson.KPDiscreteFiniteComponentProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoLineTrace
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrdinaryAction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12400000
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
open Langlands.TraceFormula Langlands.Global.ArchimedeanGL ArchimedeanUnitary
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)


private local instance (K : Type) [Field K] [NumberField K] : MeasurableSpace (InfiniteAdelicGL K 2) :=
  ArchimedeanGL.borelMeasurableSpace K 2
private local instance (K : Type) [Field K] [NumberField K] : BorelSpace (InfiniteAdelicGL K 2) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K 2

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

private theorem normalize_test {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {c : ℂ} (hc : c ≠ 0) (r : ℂ) (T X B M : E →L[ℂ] E) (h : T = c • (X ∘L B)) :
    (r / c) • (T ∘L M) = (r • X) ∘L (B ∘L M) := by
  rw [h, ContinuousLinearMap.smul_comp, smul_smul, div_mul_cancel₀ _ hc,
    ContinuousLinearMap.smul_comp]
  rfl

private theorem remove_scale {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : Set (Submodule ℂ E)) (d : Submodule ℂ E → ℝ) (P : Submodule ℂ E)
    (a : ℝ) (X B : E →L[ℂ] E)
    (h : kpDiscreteTraceWeight A (((1 : ℂ) • X) ∘L (B ∘L (kpOrdinaryLabelSpace A d a).starProjection)) P =
      if d P = a then (1 : ℂ) * kpDiscreteTraceWeight A (X ∘L B) P else 0) :
    kpDiscreteTraceWeight A (X ∘L (B ∘L (kpOrdinaryLabelSpace A d a).starProjection)) P =
      if d P = a then kpDiscreteTraceWeight A (X ∘L B) P else 0 := by
  simpa only [one_smul, one_mul] using h


/-- Removing cutoffs on regular pairs and separating the ordinary factors
gives the matching hypothesis with a single phase on each contributing summand. -/
theorem kpRankTwoRegularMatching_of_regularCutoff (hres : KPRankTwoLocalResidualStatement)
    (hmet : KPMetaplecticCorrespondenceStatement) (hm : KPRankTwoRegularCutoffStatement) :
    KPRankTwoRegularMatchingStatement := by
  intro K _ _ _ n _ hζ C
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  let : Fintype (rootsOfUnity n K) := Fintype.ofFinite _
  intro Γ p jArch UArch ν hν hfin hne Y hY Ω hΩ htr hcY E _ _ _ _ _ _ _ _
  obtain ⟨c, hvol, hprod⟩ := kpOrdinaryRestrictedProduct hres K
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvol.1.ne'
  refine (hm K n c hvol hζ C ν hν hne Y hY Ω hΩ htr hcY E).elim fun V₀ h => ⟨V₀, ?_⟩
  intro V hV W σ₀ hv hfix G S tg htg t₂ sc ms bs μw hμw F ϖ q j hc U hU f π t B hy hB ho hs
  refine (h V hV hv hfix μw B hy hB ho hs).elim fun d hd => ⟨d, hd.1, hd.2.1, ?_⟩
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
  intro μv hμ hn hc₀ hσ _ _ m _ Test Z e Tests htc matchPair H π₀
  refine (hd.2.2 D hD μv hn hc₀ hσ m htc).elim fun i h => h.elim fun hi hmatch => ?_
  let Fv := fun p : Global.FinitePlace K => (HeightOneSpectrum.adicAbv K p).Completion
  let G₁ := fun v : V => GeneralLinear 2 (Fv v.val)
  let : ∀ p, MeasurableSpace (GeneralLinear 2 (Fv p)) := fun _ => borel _
  have : ∀ p, BorelSpace (GeneralLinear 2 (Fv p)) := fun _ => ⟨rfl⟩
  let m₀ := fun v : V => kpLinearCompletionHaar i hi 1 v.val
  have : ∀ v, (m₀ v).IsHaarMeasure := fun v =>
    (kpLinearCompletionChart v.val (i v.val) (hi v.val).1 (hi v.val).2 1).isHaarMeasure_map
      (localHaar K 1 v.val)
  let T := kpAmbientTestProduct K 1 V i hi m₀
  refine (kpRankTwoFiniteTransfer K n hζ C i hi V hv D μv).elim fun r hr => ?_
  obtain ⟨A, d₀, α, _, hiA, hoA, hsA, hcut, harch⟩ :=
    hmatch r (fun v => ⟨(hr.2 v).1, (hr.2 v).2.1⟩)
  let a₀ := fun v : V => kpMatchedTraceScale (Fv v.val) 2 n 0 (r v)
  have hp : (∏ v, a₀ v) = kpOrbitalWordScale V n r 1 := by
    have hn' : (kpInfinitePowerScale K 2 n : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      unfold kpInfinitePowerScale
      have : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
      positivity
    exact (eq_div_iff hn').mpr ((mul_comm _ _).trans hr.1)
  have hex (k : Tests) (v : V) : ∃ g : SchwartzBruhat (G₁ v),
      KPLinearOrbitalMatch (r := 1) (D v) g (k.val v) :=
    ((hr.2 v).2.2 _ (k.property v)).1
  choose g hg using hex
  let g' := fun (k : Tests) (v : V) => a₀ v • g k v
  have heq (k : Tests) : T (g' k) = kpOrbitalWordScale V n r 1 • T (g k) := by
    rw [← hp]
    exact kpFiniteTestProduct_smul (G := G₁) m₀ _ _ _ _ a₀ (g k)
  obtain ⟨B₀, hb, hweight⟩ := hprod V i hi
  let M := fun a => (kpOrdinaryLabelSpace A d₀ a).starProjection
  let GLG := GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)
  let hGL := isConnectedReductive_generalLinear K (Fin (1 + 1))
  have hproj := kpOrdinaryLabelProjection (E := ↥H) π₀ (norm_canonicalL2RightAction hGL)
    A hiA hoA (discreteSpectrum K GLG hGL) hsA d₀
  let scale := fun u : SmoothCompactKernel K 2 => (α : ℂ) • u
  let L := fun a k u => T (g' k) ∘L (B₀ (scale u) ∘L M a)
  let O := fun a u f₀ => (kpOrbitalWordScale V n r 1 / (c : ℂ)) •
    (kpLinearRestrictedAction V (scale u) (kpLinearCompletionTests i hi V f₀) ∘L M a)
  have he (a k u) : O a u (g k) = L a k u := by
    unfold L
    rw [heq]
    exact normalize_test hc0 _ _ (T (g k)) (B₀ (scale u)) (M a) ((hb (scale u)).2.2 (g k)).1
  refine ⟨A, L, hiA, hoA, hsA, ?_, ?_⟩
  · intro a k s u hsu
    have ht : IsTraceClass (ordinaryDiscrete (K := K) (L a k u)) :=
      (tcDisc (K := K) _).mpr ((hproj a).2.1 (T (g' k) ∘L B₀ (scale u))
        ((tcDisc (K := K) _).mp (((hb (scale u)).2.2 (g' k)).2)))
    refine ⟨?_, ht, ?_⟩
    · intro v hv' x y hy'
      have eq := kpAmbientTestProduct_comm_outside K 1 V i hi m₀ (g' k) v hv' y
      exact (DFunLike.congr_fun eq.eq (B₀ (scale u) (M a x))).trans
        (congrArg (T (g' k)) ((hb (scale u)).1 v hv' (M a x) y hy'))
    obtain ⟨y, I, J, hI, hJ, M₁, N, hy, hi', hj', hM, hN, he'⟩ := hcut a s u k (g k) hsu (hg k)
    rw [← he]
    refine line_sub_of_cutoffs (T := t (Z a s k.val))
      (U := fun l => operatorTrace (ordinaryDiscrete (K := K)
        (ordinaryWordOperator (K := K) V l * (O a u (g k)))))
      (G := fun i l => tameScale q l * operatorTrace (quotientL2Indicator (hI i) ∘L
        kpDiscreteWordOperator (G := G) hν μw j hc U hU f (tameLetters l) ∘L Z a s k.val))
      (O := fun i l => ordinaryCutoffTrace (K := K)
        (ordinaryWordOperator (K := K) V l * (O a u (g k))) (hJ i)) hy hM.asymptotic hN.asymptotic he' ?_ ?_
    · intro l
      apply Tendsto.const_mul
      exact kpIndicator_trace_tendsto hI hi' _ (isTraceClass_postcomp _ _ (htc a s k))
    · intro l
      rw [← he] at ht
      exact ordinaryCutoffTrace_tendsto (K := K) _
        (discrete_word_traceClass (K := K) (V := V) _ ht l) hJ hj'
  intro P hPA hsp hpos
  obtain ⟨a, k, s, u, hsu, hpos⟩ := hpos
  have ha := harch P hPA hsp ⟨a, s, u, k, g k, hsu, hg k, by rw [← he] at hpos; exact hpos⟩
  have hw (a k u) : kpDiscreteTraceWeight A (L a k u) P =
      if d₀ P = a then kpDiscreteTraceWeight A (T (g' k) ∘L B₀ (scale u)) P else 0 :=
    remove_scale A d₀ P a (T (g' k)) (B₀ (scale u))
      ((hproj a).2.2 P hPA 1 (T (g' k)) (B₀ (scale u)))
  have hne : kpDiscreteTraceWeight A (T (g' k) ∘L B₀ (scale u)) P ≠ 0 := by
    intro hz
    rw [hw, hz, ite_self, Complex.zero_re] at hpos
    exact (lt_irrefl _) hpos
  obtain ⟨X,_,_,_,σ₁,hσ₁,ho₁,ht⟩ := hweight A P hPA (hiA P hPA) ⟨scale u, g' k, hne⟩
  obtain ⟨N, aN, mN, ξ, hξ, hir, hocc, _⟩ := kpOrdinaryComponentDetection K V i hi m₀ A P hPA (hiA P hPA)
  have htrace := ht N ξ hξ hir hocc
  rw [htrace] at hne
  have hnz (v : V) : Character.distribution (m₀ v) (ξ v) (hξ v) (g k v) ≠ 0 := by
    intro hz
    have hn := right_ne_zero_of_mul hne
    apply hn
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    dsimp only [g']
    rw [map_smul, hz, smul_zero]
  obtain ⟨π', hnorm⟩ := ha X σ₁ hσ₁ ho₁ ⟨s, u, hsu, left_ne_zero_of_mul hne⟩
  obtain ⟨hp', -, -, hcomp, -⟩ := kpPureArchimedeanCover K n 2 _ C.datum C.levels C.proj
  have : Finite (ConnectedComponents Γ) := hcomp
  have : CompactSpace UArch := isCompact_iff_compactSpace.mp (kpArchCharacterDensity K 2 p hp').1
  have hj : jArch.range ≤ Subgroup.center Γ := by
    rintro _ ⟨b, rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro x
    exact Subtype.ext (Subgroup.mem_center_iff.mp (C.datum.cocycle.inl_mem_center b) x.val)
  obtain ⟨Rgraph, hgraph, -, -⟩ := kpArchRegularGraph K n hζ C E
  let F₁ : (Test × SmoothCompactKernel K 2) →ₗ[ℂ] (Test × SmoothCompactKernel K 2) :=
    LinearMap.prodMap LinearMap.id ((α : ℂ) • LinearMap.id)
  obtain ⟨-, ⟨z, hz, hphaseArch⟩, hfactor⟩ := kpArchMatchedCharacter (E := E) m jArch C.ε.val hj π'
    (leftHaarMeasure K 2) σ₁ hσ₁ (Rgraph.map F₁)
    (by rintro _ ⟨⟨b,t'⟩,hbt,rfl⟩; exact ((hgraph b t').mp hbt).1)
    (by rintro _ ⟨⟨b,t'⟩,hbt,rfl⟩; exact hnorm b t' ((hgraph b t').mp hbt))
    ⟨F₁ (s,u), ⟨(s,u), (hgraph s u).mpr hsu, rfl⟩, left_ne_zero_of_mul hne⟩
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
      (N v) (ξ v) (hir v) (hξ v) ⟨k.val v, g k v, k.property v, hg k v, hnz v⟩
    obtain ⟨Bv, N', aN', mN', ξ', hξ', w, hl, hs', hw'⟩ := key
    exact ⟨Bv.obj.obj.V, Bv.obj.obj.hV1, Bv.obj.obj.hV2, Bv.obj.obj.ρ, hl.2.2.2.choose, N', aN', mN', ξ', hξ', w,
      hl, by rcases hs' with rfl | rfl <;> simp, hw'⟩
  choose M aM mM δ hδ N' aN' mN' ξ' hξ' w hl hphase using lift
  have hunit : ‖z * ∏ v, w v‖ = 1 := by
    rw [norm_mul, hz, one_mul, norm_prod]
    exact Finset.prod_eq_one fun v _ => (hphase v).1
  refine ⟨d₀ P, z * ∏ v, w v, π', M, aM, mM, δ, hδ, hunit, hfactor,
    fun v => ⟨(hl v).1,(hl v).2.1⟩, ?_⟩
  intro a' k s' u' hsu'
  have hch : (∏ v, Character.distribution (m₀ v) (ξ v) (hξ v) (g' k v)) =
      (∏ v, w v) * ∏ v, Character.distribution (μv v) (δ v) (hδ v) (k.val v) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have eq : Character.distribution (m₀ v) (ξ' v) (hξ' v) (g' k v) =
        Character.distribution (μv v) (δ v) (hδ v) (k.val v) :=
      (((hr.2 v).2.2 _ (k.property v)).2 _ (hg k v) (hl v) (hδ v) (hξ' v)).symm
    refine Eq.trans ?_ (congrArg (w v * ·) eq)
    dsimp only [g']
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      (hphase v).2 _ _ (k.property v) (hg k v), mul_left_comm]
  have ht' : operatorTrace (integratedKernel (leftHaarMeasure K 2) σ₁ hσ₁.1 (scale u')) =
      z * operatorTrace (π'.integratedAction 𝓘(ℝ, E) m s') :=
    hphaseArch (F₁ (s',u')) ⟨(s',u'), (hgraph s' u').mpr hsu', rfl⟩
  rw [hw, htrace, hch, ht']
  split
  · ring
  · rfl

/-- Regular cutoff comparison suffices together with linear residual Hecke
data and the metaplectic correspondence. -/
theorem kpRankTwoRegularCutoffReduction : KPRankTwoRegularCutoffReductionStatement := by
  intro hspeh hmet hcut
  have hres := kpRankTwoLocalResidual_of_speh hspeh
  exact kpRankTwoDiscreteMomentReduction kpDiscreteFiniteComponent
    (kpRankTwoRegularMatchingReduction hres (kpRankTwoRegularMatching_of_regularCutoff hres hmet hcut))

end Langlands.KazhdanPatterson
