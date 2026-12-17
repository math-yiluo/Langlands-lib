import Langlands.Covering.KazhdanPatterson.KPRankTwoOrbitalMatchingReductionStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoFiniteTransferProof
import Langlands.Covering.KazhdanPatterson.KPOrdinaryComponentWeightProof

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
  WeilHilbertSymbol.kpFinitePlaceHilbertPairing WeilHilbertSymbol.kpFinitePlaceLocalCocycle
  WeilHilbertSymbol.kpNumberFieldPlacePairing determinantTwist
open scoped NNReal CategoryTheory.MonObj
open Langlands.Automorphic.GeneralLinearLocalChart
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

section Scaling
variable {A : Type} [Group A] {S : Type} [Fintype S]
  {G : S → Type} [∀ p, Group (G p)] [∀ p, TopologicalSpace (G p)]
  [∀ p, MeasurableSpace (G p)] [∀ p, BorelSpace (G p)]
  [∀ p, SecondCountableTopology (G p)] (μv : ∀ p, Measure (G p)) [∀ p, (μv p).IsHaarMeasure]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : A →* (E →L[ℂ] E)) (j : ∀ p, G p →* A) (hn : ∀ a x, ‖π a x‖ = ‖x‖)
  (hc : ∀ p x, Continuous fun g => π (j p g) x)

/-- Simultaneous scaling of the local tests multiplies the ordered product
operator by the product of the scalars. -/
theorem kpFiniteTestProduct_smul (a : S → ℂ) (f : ∀ p, SchwartzBruhat (G p)) :
    kpFiniteTestProduct μv π j hn hc (fun p => a p • f p) =
      (∏ p, a p) • kpFiniteTestProduct μv π j hn hc f := by
  let B := fun p => heckeOperator (μv p) π (j p) hn (hc p) (f p)
  let C := fun p => heckeOperator (μv p) π (j p) hn (hc p) (a p • f p)
  have h (p : S) (x : E) : C p x = a p • B p x := by
    change (∫ g, (a p * f p g) • π (j p g) x ∂μv p) = a p • ∫ g, f p g • π (j p g) x ∂μv p
    rw [← integral_smul]
    simp only [mul_smul]
  have aux (l : List S) (x : E) : (l.map C).prod x = (l.map a).prod • (l.map B).prod x := by
    induction l with
    | nil => simp only [List.map_nil, List.prod_nil, one_smul]
    | cons p l ih =>
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, h, ih, map_smul, mul_smul]
  apply ContinuousLinearMap.ext
  intro x
  have h' := aux Finset.univ.toList x
  rw [Finset.prod_map_toList] at h'
  exact h'

end Scaling

/-- Transfer the ordinary component formula to all anti-genuine tuples
while retaining the same line remainders. -/
theorem kpRankTwoOrbitalMatchingReduction : KPRankTwoOrbitalMatchingReductionStatement := by
  intro hm K _ _ _ n _ hζ C Γ ν hν hfin hne Y hY Ω hΩ htr hcY E _ _ _ _ _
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
  refine (hd.2 D hD μv hn hc₀ hσ m htc).elim fun i h => h.elim fun hi hmatch => ?_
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
  refine (hmatch r (fun v => ⟨(hr.2 v).1, (hr.2 v).2.1⟩)).elim fun A h => h.elim fun L hL => ?_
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
  refine ⟨A, fun a k s => T (g' k) ∘L L a s, hL.1, hL.2.1, hL.2.2.1, ?_, ?_⟩
  · intro a k s
    have htest := hL.2.2.2.1 a s
    refine ⟨?_, htest.2.2 (g' k), ?_⟩
    · intro v hv' x y hy'
      have eq := kpAmbientTestProduct_comm_outside K 1 V i hi m₀ (g' k) v hv' y
      exact (DFunLike.congr_fun eq.eq (L a s x)).trans (congrArg (T (g' k)) (htest.1 v hv' x y hy'))
    · dsimp only
      rw [heq]
      exact hL.2.2.2.2.1 a s k (g k) (hg k)
  intro P hPA hsp hpos
  have hpos' : ∃ a s, ∃ (k : Tests) (f : ∀ v, SchwartzBruhat (G₁ v)),
      (∀ v, KPLinearOrbitalMatch (r := 1) (D v) (f v) (k.val v)) ∧
      0 < (kpDiscreteTraceWeight A ((kpOrbitalWordScale V n r 1 • T f) ∘L L a s) P).re := by
    obtain ⟨a,k,s,hpos⟩ := hpos
    refine ⟨a,s,k,g k,hg k,?_⟩
    rw [← heq]
    exact hpos
  refine (hL.2.2.2.2.2 P hPA hsp hpos').elim fun b h => h.elim fun u h => h.elim fun Q h =>
    h.elim fun M h => h.elim fun aM h => h.elim fun mM h => h.elim fun δ h => h.elim fun hδ h =>
    h.elim fun N h => h.elim fun aN h => h.elim fun mN h => h.elim fun ξ h => h.elim fun hξ h =>
    h.elim fun N' h => h.elim fun aN' h => h.elim fun mN' h => h.elim fun ξ' h =>
    h.elim fun hξ' h => h.elim fun w h => ?_
  have hl := h.2.2.1
  have hphase := h.2.2.2.2.1
  have hu : ‖u * ∏ v, w v‖ = 1 := by
    rw [norm_mul, h.1, one_mul, norm_prod]
    exact Finset.prod_eq_one fun v _ => (hphase v).1
  refine ⟨b,u * ∏ v, w v,Q,M,aM,mM,δ,hδ,hu,h.2.1,fun v => ⟨(hl v).1,(hl v).2.1⟩,?_⟩
  refine h.2.2.2.2.2.2.elim fun f₀ hf₀ => ?_
  refine (kpOrdinaryComponentWeight K V i hi m₀ A P hPA (hL.1 P hPA) N ξ hξ
    h.2.2.2.1 h.2.2.2.2.2.1).elim fun f₁ hf₁ => ?_
  intro a k s
  have htest := hL.2.2.2.1 a s
  have hw := hf₁.2 (L a s) htest.2.1 htest.2.2
  have hw₀ : kpDiscreteTraceWeight A (T f₁ ∘L L a s) P = (if b = a then u * Q s else 0) := by
    have hunit : (∏ v, Character.distribution (m₀ v) (ξ v) (hξ v) (f₀ v)) = 1 :=
      Finset.prod_eq_one fun v _ => hf₀.1 v
    exact (mul_one _).symm.trans ((congrArg (_ * ·) hunit.symm).trans
      ((hw f₀).symm.trans (hf₀.2 a s)))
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
  refine (hw (g' k)).trans ((congrArg₂ (· * ·) hw₀ hch).trans ?_)
  split
  · rw [mul_right_comm u, ← mul_assoc]
  · exact zero_mul _

end Langlands.KazhdanPatterson
