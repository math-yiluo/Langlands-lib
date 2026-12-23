import Langlands.Covering.KazhdanPatterson.KPOrdinaryWordCellStatement
import Langlands.Covering.KazhdanPatterson.KPOrdinaryWordConvolutionProof
import Langlands.Covering.KazhdanPatterson.KPJointPeriodLinearity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 320000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic Langlands.TraceFormula Langlands.HarmonicAnalysis
open DiscreteHeckeIsolation GeneralLinearLocalChart ArchimedeanGL GroupSchemeFunctions
open GeneralLinearGroupPoints NumberField IsDedekindDomain CompletionPadic
open Langlands.ClassFieldTheory.Global.Artin

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)


open RankTwoMoments KPArchRadial KPTraceCoverData GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
private local instance (K : Type) [Field K] [NumberField K] (v : Global.FinitePlace K) :
    TotallyDisconnectedSpace (PlaceGroupPoints K
      (GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)) (.inr v)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K 1 v

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration
open Langlands.Global.RestrictionSplitCentre
open scoped _root_.Topology NNReal
set_option quotPrecheck false
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
open scoped CompactlySupported
set_option maxHeartbeats 2500000
attribute [local irreducible] IsTraceClass leftModulus operatorTrace

private theorem trace_extension {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (P : Submodule ℂ E) [CompleteSpace P] (T : E →L[ℂ] E)
    (h : Commute P.starProjection T)
    (ht : IsTraceClass (P.orthogonalProjectionOnto ∘L T ∘L P.subtypeL)) :
    IsTraceClass (T * P.starProjection) ∧ operatorTrace (T * P.starProjection) =
      operatorTrace (P.orthogonalProjectionOnto ∘L T ∘L P.subtypeL) := by
  obtain ⟨ht', _, he⟩ := operatorTraceCyclicity P E _ P.subtypeL P.orthogonalProjectionOnto ht
  have hid : P.orthogonalProjectionOnto ∘L P.subtypeL = ContinuousLinearMap.id ℂ P :=
    ContinuousLinearMap.ext fun x => P.orthogonalProjectionOnto_mem_subspace_eq_self x
  rw [hid, ContinuousLinearMap.comp_id] at he
  have heq : (P.subtypeL ∘L (P.orthogonalProjectionOnto ∘L T ∘L P.subtypeL)) ∘L
      P.orthogonalProjectionOnto = T * P.starProjection := by
    ext1 x
    change (P.starProjection * T) (P.starProjection x) = T (P.starProjection x)
    rw [h.eq]
    change T (P.starProjection (P.starProjection x)) = T _
    rw [Submodule.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _)]
  rw [← heq]
  exact ⟨ht', he⟩

private theorem scaled_limit {a q : ℝ → ℂ} {M c v : ℂ} (hM : M ≠ 0) (z : ℂ)
    (h : Tendsto (fun r => a r - q r) atTop (𝓝 ((M⁻¹ * c) * v))) :
    Tendsto (fun r => (M * z) * a r - (M * z) * q r) atTop (𝓝 ((z * c) * v)) := by
  have e : M * z * (M⁻¹ * c * v) = z * c * v := by
    rw [mul_comm M, mul_assoc, ← mul_assoc M, ← mul_assoc M, mul_inv_cancel₀ hM, one_mul, mul_assoc]
  rw [← e]
  exact (h.const_mul (M * z)).congr' (Eventually.of_forall fun _ => mul_sub _ _ _)

private theorem undo_chart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Group X] [Group Y] (e : X ≃ₜ* Y) (f : Y → ℂ)
    (hc : Continuous (f ∘ e)) (hk : HasCompactSupport (f ∘ e)) :
    Continuous f ∧ HasCompactSupport f := by
  have he : (f ∘ e) ∘ e.symm = f := funext fun x => congrArg f (e.apply_symm_apply x)
  refine ⟨he ▸ hc.comp e.symm.continuous, ?_⟩
  rw [← he]
  exact hk.comp_homeomorph e.symm.toHomeomorph

private theorem cancel_word {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M c : ℂ} (hM : M ≠ 0) {A T : E} (ha : A = M • T) : (M⁻¹ * c) • A = c • T := by
  rw [ha, smul_smul, mul_comm M⁻¹, mul_assoc, inv_mul_cancel₀ hM, mul_one]

private theorem scaled_extension {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (P : Submodule ℂ E) [CompleteSpace P] (T A : E →L[ℂ] E)
    {M c : ℂ} (hM : M ≠ 0) (ha : A = M • T) (h : Commute P.starProjection T)
    (ht : IsTraceClass (P.orthogonalProjectionOnto ∘L A ∘L P.subtypeL)) :
    let J := (M⁻¹ * c) • A
    IsTraceClass (J * P.starProjection) ∧ operatorTrace (J * P.starProjection) =
      (M⁻¹ * c) * operatorTrace (P.orthogonalProjectionOnto ∘L A ∘L P.subtypeL) := by
  intro J
  have hcomm : Commute P.starProjection J := by
    unfold J
    rw [cancel_word hM ha, Commute, SemiconjBy, mul_smul_comm, smul_mul_assoc, h.eq]
  have hjd : P.orthogonalProjectionOnto ∘L J ∘L P.subtypeL =
      (M⁻¹ * c) • (P.orthogonalProjectionOnto ∘L A ∘L P.subtypeL) := by
    ext1 x
    exact map_smul P.orthogonalProjectionOnto _ (A x)
  have htc : IsTraceClass (P.orthogonalProjectionOnto ∘L J ∘L P.subtypeL) := by
    rw [hjd]
    exact isTraceClass_smul _ _ ht
  obtain ⟨htr, he⟩ := trace_extension P J hcomm htc
  exact ⟨htr, he.trans ((congrArg operatorTrace hjd).trans (operatorTrace_smul _ _ ht))⟩

private theorem period_cutoff {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (Δ : Subgroup G) [DiscreteTopology Δ]
    [MeasurableSpace (LeftQuotient Δ)] [BorelSpace (LeftQuotient Δ)]
    (δ : Measure G) [δ.IsHaarMeasure] (ν : Measure (LeftQuotient Δ)) [IsFiniteMeasure ν]
    (hν : IsCompatible Δ δ Measure.count ν) (F : C_c(G, ℂ))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (R : Representation ℂ G E)
    (hU : ∀ g x, U (R g x) = quotientRightRegular Δ ν hν.right_invariant g (U x))
    (P : Submodule ℂ E) [CompleteSpace P] (J : E →L[ℂ] E)
    (hJ : ∀ x, J x = ∫ m, F m • R m x ∂δ) (htr : IsTraceClass (J * P.starProjection))
    (b : PeriodCells (LeftQuotient Δ)) {D : ℝ → Set (LeftQuotient Δ)}
    (hm : ∀ r, MeasurableSet (D r)) (hk : ∀ r, IsCompact (D r))
    (ho : Tendsto (fun r => ν (D r)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun i => (∫ x in D i, twistedKernelDiagonal Δ (MonoidHom.id G) (fun _ h => h) F x ∂ν) -
      ∫ x in D i, b.diagonal (isometryConj U (J * Pᗮ.starProjection)) x ∂ν)
      atTop (𝓝 (operatorTrace (J * P.starProjection))) := by
  have hconv : kpQuotientConvolution Δ δ ν hν F = isometryConj U J := by
    ext1 y
    obtain ⟨x,rfl⟩ := U.surjective y
    rw [isometryConj_apply, hJ, kpQuotientConvolution.apply]
    refine Eq.symm (((U.toLinearIsometry.integral_comp_comm _).symm).trans ?_)
    apply integral_congr_ae
    filter_upwards with s
    change U (F s • R s x) = _
    rw [map_smul, hU]
  have heq : kpQuotientConvolution Δ δ ν hν F = isometryConj U (J * P.starProjection) +
      isometryConj U (J * Pᗮ.starProjection) := by
    rw [hconv]
    ext1 x
    change U (J (U.symm x)) = U (J (P.starProjection (U.symm x))) + U (J (Pᗮ.starProjection (U.symm x)))
    rw [← map_add, ← map_add, Submodule.starProjection_add_starProjection_orthogonal]
  have hlim := kpQuotientConvolution.cutoff Δ δ ν hν F b
    (isTraceClass_isometryConj U _ htr) heq hm hk ho
  rw [operatorTrace_isometryConj _ _ htr] at hlim
  exact hlim

private theorem scaled_period_cutoff {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (Δ : Subgroup G) [DiscreteTopology Δ]
    [MeasurableSpace (LeftQuotient Δ)] [BorelSpace (LeftQuotient Δ)]
    (δ : Measure G) [δ.IsHaarMeasure] (ν : Measure (LeftQuotient Δ)) [IsFiniteMeasure ν]
    (hν : IsCompatible Δ δ Measure.count ν) (F : C_c(G, ℂ))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (R : Representation ℂ G E)
    (hU : ∀ g x, U (R g x) = quotientRightRegular Δ ν hν.right_invariant g (U x))
    (P : Submodule ℂ E) [CompleteSpace P] (A T : E →L[ℂ] E)
    (M c z : ℂ) (hM : M ≠ 0) (ha : A = M • T) (h : Commute P.starProjection T)
    (ht : IsTraceClass (P.orthogonalProjectionOnto ∘L A ∘L P.subtypeL))
    (k : G → ℂ) (hF : ⇑F = k) (hT : ∀ x, (c • T) x = ∫ m, k m • R m x ∂δ)
    (b : PeriodCells (LeftQuotient Δ)) {D : ℝ → Set (LeftQuotient Δ)}
    (hm : ∀ r, MeasurableSet (D r)) (hk : ∀ r, IsCompact (D r))
    (ho : Tendsto (fun r => ν (D r)ᶜ) atTop (𝓝 0)) :
    let J := (M⁻¹ * c) • A
    Tendsto (fun i => (M * z) * (∫ x in D i, twistedKernelDiagonal Δ (MonoidHom.id G) (fun _ h => h) k x ∂ν) -
      (M * z) * ∫ x in D i, b.diagonal (isometryConj U (J * Pᗮ.starProjection)) x ∂ν)
      atTop (𝓝 ((z * c) * operatorTrace (P.orthogonalProjectionOnto ∘L A ∘L P.subtypeL))) := by
  intro J
  obtain ⟨htr, htr'⟩ := scaled_extension (c := c) P T A hM ha h ht
  have hJ (x) : J x = ∫ m, F m • R m x ∂δ := by
    unfold J
    rw [cancel_word hM ha, hF, hT]
  have hlim := period_cutoff Δ δ ν hν F U R hU P J hJ htr b hm hk ho
  change operatorTrace (J * P.starProjection) = _ at htr'
  rw [htr', hF] at hlim
  exact scaled_limit hM z hlim

section
variable {K : Type} [Field K] [NumberField K]
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
local notation "H" => CanonicalL2 K 1
local notation "δ₀" => Measure.map (normOneAdelicHomeomorph K 2) (Measure.haar : Measure (normOneSubgroup K GLG))
local notation "hGL" => isConnectedReductive_generalLinear K (Fin 2)
private theorem commutation (L : C_c(AdelicGroupPoints K GLG, ℂ)) :
    Commute (discreteSpectrum K (GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of K))
      (isConnectedReductive_generalLinear K (Fin (1+1)))).starProjection (ordinaryAction (F := K) L) :=
  commute_discrete_canonical (isConnectedReductive_generalLinear K (Fin (1+1))) L (L.continuous.integrable_of_hasCompactSupport L.hasCompactSupport)

private theorem action_formula (L : C_c(AdelicGroupPoints K GLG, ℂ)) (x : H) :
    ordinaryAction (F := K) L x = ∫ y, L y • canonicalL2BoundedRightAction hGL y x ∂Measure.haar := rfl

private theorem split_action [T2Space (AdelicGL K 2)]
    [LocallyCompactSpace (AdelicGL.determinantNormOne K 2)]
    [SecondCountableTopology (AdelicGL.determinantNormOne K 2)]
    [MeasurableSpace (AdelicGL.determinantNormOne K 2)] [BorelSpace (AdelicGL.determinantNormOne K 2)]
    [(δ₀).IsHaarMeasure] (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
    {a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inr v))) → ℂ}
    {t : ∀ v : Global.FinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inl v)) → ℂ}
    (hk : Continuous (kpJointFullLinearTest a t)) (hK : HasCompactSupport (kpJointFullLinearTest a t)) (x : H) :
    (kpTraceLinearSplitScale K 1 α 1 • ordinaryAction (F := K) (jointPeriodTest hk hK)) x =
      ∫ m, kpJointLinearTest (kpJointSplitSource α a) t m • kpTraceLinearAction K 1 m x ∂δ₀ := by
  have he := kpJointLinearOperator.apply α (δ₀) hk hK x
  rw [kpJointLinearOperator.canonical] at he
  exact he

private theorem action_from_integral (A : H →L[ℂ] H) (M : ℂ) (L : C_c(AdelicGroupPoints K GLG, ℂ))
    (h : ∀ x, A x = M • ∫ y, L y • canonicalL2BoundedRightAction hGL y x ∂Measure.haar) :
    A = M • ordinaryAction (F := K) L := by
  apply ContinuousLinearMap.ext
  intro x
  rw [_root_.smul_apply, action_formula (K := K) L, h]
end

attribute [local irreducible] GroupScheme.GeneralLinear.corepresentableBy discreteSpectrum
  kpTraceLinearUnitary kpTraceLinearAction jointMomentScale ordinaryAction isometryConj

set_option maxHeartbeats 5500000 in
/-- Recover the ordinary discrete trace by subtracting the cell diagonal of
the continuous action, without a factorization of the infinite test. -/
theorem kpOrdinaryWordCell : KPOrdinaryWordCellStatement := by
  intro K _ _ _ _ G N Δ X ν P U _ _ _ _ hfin α _ b D hm hk ho c V g f t a B hB z l M J Q
  have hδ := (kpTraceLinearUnitary.haar (K := K) (r := 1)).1
  have hδr := (kpTraceLinearUnitary.haar (K := K) (r := 1)).2
  let A := ordinaryWordOperator (K := K) V l * B
  let t' := kpJointWordLinear (tameLetters l) t
  have h := (kpOrdinaryWordConvolution K V g f).2 l
  have ht := undo_chart (adelicHomeomorph K 2) (kpJointFullLinearTest a t') h.1 h.2.1
  have ha := action_from_integral (K := K) A M (jointPeriodTest ht.1 ht.2) h.2.2
  have hdisc := discrete_word_traceClass (K := K) (V := V) B hB l
  let : MeasurableSpace X := borel _
  have : BorelSpace X := ⟨rfl⟩
  have : T2Space (↥N) := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
  have : DiscreteTopology Δ := kpTraceNormOneRational_discrete K 2
  let δ := Measure.map (normOneAdelicHomeomorph K 2) (Measure.haar : Measure (normOneSubgroup K G))
  have hν : IsCompatible Δ δ Measure.count ν := ordinaryPeriodMeasure_compatible (F := K) (r := 1)
  let L := jointPeriodTest ht.1 ht.2
  let F := ordinaryJointKernel α ht.1 ht.2
  have hF := ordinaryJointKernel_eq α ht.1 ht.2
  let U₀ : CanonicalL2 K 1 ≃ₗᵢ[ℂ] Lp ℂ 2 ν := U
  have hu (m : ↥N) (x : CanonicalL2 K 1) : U₀ (kpTraceLinearAction K 1 m x) =
      quotientRightRegular Δ ν hν.right_invariant m (U₀ x) :=
    kpTraceLinearUnitary.intertwine (K := K) (r := 1) hν.right_invariant m x
  have hcut := scaled_period_cutoff (G := ↥N) (E := CanonicalL2 K 1) Δ δ ν hν F U₀ (kpTraceLinearAction K 1) hu
    (discreteSpectrum K (GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of K))
      (isConnectedReductive_generalLinear K (Fin (1+1))))
  have ht' := commutation (K := K) L
  have ht'' := split_action (K := K) α ht.1 ht.2
  have hdisc' := (tcDisc (K := K) A).mp hdisc
  have cutA := hcut A
  have cutT := cutA (ordinaryAction (F := K) L)
  have cutM := cutT M c z (jointMomentScale_ne_zero V l)
  have cutEq := cutM ha
  have hp := cutEq ht'
  have hcut' := hp hdisc'
  have hlim := hcut' (kpJointLinearTest (kpJointSplitSource α a) t') hF ht'' b hm hk ho
  rw [← traceDisc (K := K) A] at hlim
  exact hlim

end Langlands.KazhdanPatterson
