import Langlands.Covering.KazhdanPatterson.KPOrdinaryRestrictedProductStatement
import Langlands.Covering.KazhdanPatterson.KPOrdinaryRestrictedTraceProof
import Langlands.TraceFormula.L2Factorization.TraceTransfer
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation CompletionPadic
open Langlands.Unramified Langlands.Correspondence
open RankTwoMoments Langlands.BaseChange
open OperatorDeterminantSlice

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity RestrictedTensor
open HarmonicAnalysis
open scoped Classical
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace LocalFieldTopology.generalLinear_secondCountableTopology

open GeneralLinearLocalChart ArchimedeanUnitary ArchimedeanGL

private local instance (K : Type) [Field K] [NumberField K] : MeasurableSpace (InfiniteAdelicGL K (1 + 1)) :=
  ArchimedeanGL.borelMeasurableSpace K (1 + 1)
private local instance (K : Type) [Field K] [NumberField K] : BorelSpace (InfiniteAdelicGL K (1 + 1)) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K (1 + 1)

attribute [local irreducible] IsTraceClass leftModulus operatorTrace
open L2Factorization

private theorem prod_attach_commute {Idx M : Type} [Monoid M] (V : Finset Idx) (X : Idx → M)
    (Y : V → M) (hc : ∀ p q, p ≠ q → Commute (X p) (X q)) (hY : ∀ p, X p.val = Y p) :
    (V.toList.map X).prod = (Finset.univ.toList.map Y).prod := by
  have hp : V.toList.Perm ((Finset.univ : Finset V).toList.map Subtype.val) := by
    refine (List.perm_ext_iff_of_nodup V.nodup_toList
      (Finset.univ.nodup_toList.map Subtype.val_injective)).mpr ?_
    intro a
    simp
  have h := List.Perm.prod_eq' (hp.map X) (by
    rw [List.pairwise_map]
    exact V.nodup_toList.imp (fun {p q} h => hc p q h))
  rw [List.map_map, show X ∘ (Subtype.val : V → Idx) = Y from funext hY] at h
  exact h

private theorem weight_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : Set (Submodule ℂ E)) (P : Submodule ℂ E) (c : ℂ) (T : E →L[ℂ] E) :
    kpDiscreteTraceWeight A (c • T) P = c * kpDiscreteTraceWeight A T P := by
  unfold kpDiscreteTraceWeight
  split
  · rename_i h
    have : CompleteSpace P := h.2.completeSpace_coe
    dsimp only
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, operatorTrace_smul_any]
  · rw [mul_zero]

private theorem disc_scale {K : Type} [Field K] [NumberField K]
    (c : ℂ) (hc : c ≠ 0) (T : CanonicalL2 K 1 →L[ℂ] CanonicalL2 K 1)
    (h : IsTraceClass (ordinaryDiscrete (K := K) (c • T))) :
    IsTraceClass (ordinaryDiscrete (K := K) T) := by
  rw [tcDisc, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul] at h
  rw [tcDisc]
  simpa only [inv_smul_smul₀ hc] using isTraceClass_smul c⁻¹ _ h

section Factor
variable {K : Type} [Field K] [NumberField K]
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (1 + 1))
local notation "U" => integralOpenSubgroup K 1
local notation "hU" => isCompact_integralOpenSubgroup K 1
local notation "m₀" => localHaar K 1
local notation "e∞" => GeneralLinearGroupPoints.infiniteHomeomorph K (1 + 1)
local notation "μ∞" => archimedeanChartHaar e∞
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K GLG (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K 1 p

private local instance (p : Global.FinitePlace K) :
    MeasurableSpace (GeneralLinear (1 + 1) (HeightOneSpectrum.adicAbv K p).Completion) := borel _
private local instance (p : Global.FinitePlace K) :
    BorelSpace (GeneralLinear (1 + 1) (HeightOneSpectrum.adicAbv K p).Completion) := ⟨rfl⟩

local notation "H" => CanonicalL2 K 1
local notation "R" => Rb K GLG hGL
local notation "G₀" => fun p : Global.FinitePlace K => PlaceGroupPoints K GLG (Sum.inr p)
set_option hygiene false in
local notation "Fv" => fun p : Global.FinitePlace K => (HeightOneSpectrum.adicAbv K p).Completion
local notation "G" => fun p : Global.FinitePlace K => GeneralLinear (1 + 1) ((Fv) p)
local notation "hn" => norm_Rb K GLG hGL
local notation "hc" => continuous_αq K GLG hGL

private def placeOp (p : Global.FinitePlace K) (f : SchwartzBruhat ((G₀) p)) : H →L[ℂ] H :=
  heckeOperator (m₀ p) R (ofPlace K GLG (.inr p)) hn (hc p) f

private theorem place_comm (p q : Global.FinitePlace K) (hpq : p ≠ q)
    (f : SchwartzBruhat ((G₀) p)) (g : SchwartzBruhat ((G₀) q)) :
    Commute (placeOp p f) (placeOp q g) := by
  unfold placeOp heckeOperator
  apply integratedIsometricAction_comm
  intro x
  symm
  apply integratedIsometricAction_comm
  exact fun y => (commute_αq_αq K GLG hGL hpq y x).symm.eq

private theorem place_transport (p : Global.FinitePlace K) (e : FiniteCompletion K p ≃+* (Fv) p)
    (he : Continuous e ∧ Continuous e.symm) (f : SchwartzBruhat ((G) p)) :
    let C := kpLinearCompletionChart p e he.1 he.2 1
    letI := C.isHaarMeasure_map (m₀ p)
    placeOp p (Hecke.TestFunction.pullback C.toHomeomorph f) =
      heckeOperator ((m₀ p).map C) R (kpLinearTestPlace p e 1) hn
        (kpAmbientTestPlace_continuous K 1 p e he) f := by
  intro C
  let mp : MeasurePreserving C.toHomeomorph.toMeasurableEquiv (m₀ p) ((m₀ p).map C) :=
    ⟨C.continuous.measurable, rfl⟩
  apply ContinuousLinearMap.ext
  intro x
  have h := mp.integral_comp' (fun y => f y • R (kpLinearTestPlace p e 1 y) x)
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards [] with y
  have hj : kpLinearTestPlace p e 1 (C y) = ofPlace K GLG (.inr p) y :=
    congrArg (ofPlace K GLG (.inr p)) (C.symm_apply_apply y)
  change f (C y) • R (ofPlace K GLG (.inr p) y) x = f (C y) • R (kpLinearTestPlace p e 1 (C y)) x
  rw [hj]

variable (V : Finset (Global.FinitePlace K))
local notation "Q" => tailFixed K GLG hGL U V
local notation "π" => αinf K GLG hGL
local notation "hnπ" => fun a x => norm_Rb K GLG hGL (ofInfinite K GLG a) x
set_option hygiene false in
local notation "hmπ" => fun x => (continuous_αinf K GLG hGL x).aestronglyMeasurable

private def levelOp (g : SmoothCompactKernel K (1 + 1)) : H →L[ℂ] H :=
  integratedIsometricAction μ∞ π hnπ hmπ _ (integrable_archimedeanKernel_pullback e∞ g) ∘L
    (Q).starProjection

private theorem level_outside (g : SmoothCompactKernel K (1 + 1)) :
    OutsideFixed (K := K) V (levelOp V g) := by
  intro p hp x k hk
  have hx : levelOp V g x ∈ Q :=
    integratedIsometricAction_mapsTo μ∞ π (fun a => inner_Rb K GLG hGL (ofInfinite K GLG a))
      hnπ hmπ _ (integrable_archimedeanKernel_pullback e∞ g) Q
      (tailFixed_invariant_inf K GLG hGL U V) _ ((Q).starProjection_apply_mem x)
  let : TopologicalSpace (FiniteLocalGL K (1 + 1) p) := canonicalTopology K 1 p
  have h : (localChart K 1 p).symm k ∈ U p := by
    apply (mem_glIntegralSubgroup_iff K 1 p _).mpr
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact hk
  exact mem_tailFixed.mp hx _ (ofPlace_mem_compactTail U hp h)

private theorem level_comm (g : SmoothCompactKernel K (1 + 1)) (p : Global.FinitePlace K)
    (hp : p ∈ V) (x : (G₀) p) : Commute (levelOp V g) (αq K GLG hGL p x) := by
  unfold levelOp
  symm
  apply Commute.mul_right
  · exact integratedIsometricAction_comm μ∞ π hnπ hmπ _ (integrable_archimedeanKernel_pullback e∞ g)
      _ (fun y => (commute_αq_αinf K GLG hGL p x y).eq)
  · exact tailProjection_commute U hn V (ofPlace K GLG (.inr p) x)
      (fun _ h => commute_ofPlace_of_mem_compactTail U hp x h)

private theorem split_ordinary (K : Type) [Field K] [NumberField K] :
    ∃ c : ℝ, KPOrdinaryHaarScale K c ∧
    ∀ (V : Finset (Global.FinitePlace K)) (g : SmoothCompactKernel K (1 + 1))
      (f : ∀ p : Global.FinitePlace K, SchwartzBruhat (PlaceGroupPoints K
        (GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)) (.inr p))),
      kpLinearRestrictedAction V g f = (c : ℂ) •
        ((V.toList.map fun p => placeOp p (f p)).prod ∘L levelOp V g) := by
  let h := isConnectedReductive_generalLinear K (Fin (1 + 1))
  let a := GeneralLinearGroupPoints.infiniteHomeomorph K (1 + 1)
  obtain ⟨c,hc',hb,hs⟩ := exists_restrictedTest_split_box (integralOpenSubgroup K 1) h
    (isCompact_integralOpenSubgroup K 1) (isUniformlyIntegral_glIntegralFamily K (1 + 1))
    (eventually_mem_integralOpenSubgroup K 1) (localHaar K 1) (archimedeanChartHaar a) ∅
    (fun p _ => localHaar_integralOpenSubgroup K 1 p)
  refine ⟨c, ⟨hc', fun W => ?_⟩, fun V g f => ?_⟩
  · simpa only [Finset.prod_empty, mul_one] using hb W
  · have t := hs V (Finset.empty_subset V) _ (integrable_archimedeanKernel_pullback a g) f
      (kpLinearRestrictedTest_integrable V g f)
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul] at t
    exact t

end Factor

/-- The product of local integrals and the infinite integral at the outside
level has precisely the product of the local and infinite traces as weight. -/
theorem kpOrdinaryRestrictedProduct : KPOrdinaryRestrictedProductStatement := by
  intro hr K _ _ _
  obtain ⟨c, hc, hs⟩ := split_ordinary K
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.1.ne'
  refine ⟨c, hc, ?_⟩
  intro H R Fv V e he G j
  let : ∀ p, MeasurableSpace (G p) := fun _ => borel _
  have : ∀ p, BorelSpace (G p) := fun _ => ⟨rfl⟩
  intro m
  have : ∀ p, (m p).IsHaarMeasure := fun p =>
    (kpLinearCompletionChart p.val (e p.val) (he p.val).1 (he p.val).2 1).isHaarMeasure_map
      (GeneralLinearLocalChart.localHaar K 1 p.val)
  intro Y
  let L := levelOp V
  let T := fun (g : SmoothCompactKernel K 2) (f : ∀ p, SchwartzBruhat (G p)) =>
    kpLinearRestrictedAction V g (kpLinearCompletionTests e he V f)
  have hprod (f : ∀ p, SchwartzBruhat (G p)) :
      (V.toList.map fun p => placeOp p (kpLinearCompletionTests e he V f p)).prod = Y f := by
    unfold Y kpAmbientTestProduct kpFiniteTestProduct
    refine prod_attach_commute V _ _ (fun p q h => place_comm p q h _ _) ?_
    intro p
    rw [kpLinearCompletionTests, dite_eq_left p.property]
    exact place_transport p.val (e p.val) (he p.val) (f p)
  have hsplit (g f) : T g f = (c : ℂ) • (Y f ∘L L g) := by
    unfold T
    rw [hs, hprod]
  obtain ⟨ht,hw⟩ := kpOrdinaryRestrictedTrace hr K c hc V e he
  refine ⟨L, fun g => ⟨level_outside V g, ?_, fun f => ⟨hsplit g f, ?_⟩⟩, ?_⟩
  · intro p x
    exact level_comm V g p.val p.property
      ((kpLinearCompletionChart p.val (e p.val) (he p.val).1 (he p.val).2 1).symm x)
  · apply disc_scale (c : ℂ) hc0
    rw [← hsplit]
    exact ht g f
  rintro A P hPA hi ⟨g₀,f₀,hne⟩
  have heq (g f) : kpDiscreteTraceWeight A (T g f) P =
      (c : ℂ) * kpDiscreteTraceWeight A (Y f ∘L L g) P := by
    rw [hsplit, weight_smul]
  have hn : kpDiscreteTraceWeight A (T g₀ f₀) P ≠ 0 := by
    rw [heq]
    exact mul_ne_zero hc0 hne
  obtain ⟨X,_,_,_,σ,hσ,ho,htrace⟩ := hw A P hPA hi ⟨g₀,f₀,hn⟩
  refine ⟨X,inferInstance,inferInstance,inferInstance,σ,hσ,ho,?_⟩
  intro W _ _ τ hτ hiτ hoc g f
  apply mul_left_cancel₀ hc0
  rw [← heq, ← mul_assoc]
  exact htrace W τ hτ hiτ hoc g f

end Langlands.KazhdanPatterson
