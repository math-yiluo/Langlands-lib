import Langlands.Covering.KazhdanPatterson.KPFixedCentreSphericalInfinity
import Langlands.Covering.KazhdanPatterson.KPTraceRadialPowers
import Langlands.TraceFormula.AdelicFactorizationLocalControl

/-! # Recovering a spherical automorphic form from a radial trace -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open scoped _root_.InnerProductSpace
open FiniteVectors

/-- Project a fixed vector onto a finite orbit span with which it has nonzero pairing. -/
private theorem fixed_of_finite_orbits {B V H : Type*} [Group B] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : Representation ℂ B V) (hf : ∀ v, IsFiniteVector ρ v)
    (j : V →ₗ[ℂ] H) (hj : Function.Injective j) (hd : DenseRange j)
    (π : B → H ≃ₗᵢ[ℂ] H) (he : ∀ k v, π k (j v) = j (ρ k v))
    (x : H) (hx : x ≠ 0) (hk : ∀ k, π k x = x) :
    ∃ y : V, y ≠ 0 ∧ ∀ k, ρ k y = y := by
  obtain ⟨v,hv⟩ : ∃ v, ⟪x,j v⟫_ℂ ≠ 0 := by
    by_contra! hn
    exact hx (inner_self_eq_zero.mp (hd.induction_on x
      (p := fun y => ⟪x,y⟫_ℂ = 0)
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hn))
  let W := (orbitSpan ρ v).map j
  have hfin : Module.Finite ℂ (orbitSpan ρ v) := hf v
  have : FiniteDimensional ℂ W := Module.Finite.map (orbitSpan ρ v) j
  obtain ⟨y,hy,hey⟩ := show W.starProjection x ∈ W from W.orthogonalProjectionOnto x |>.property
  have hz := W.starProjection_inner_eq_zero x (j v) ⟨v, self_mem_orbitSpan ρ v, rfl⟩
  refine ⟨y,fun h => hv (by simpa only [← hey,h,map_zero,sub_zero] using hz),fun k => hj ?_⟩
  rw [hey, ← he, hey]
  symm
  apply W.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [← hey,he]
    exact ⟨_,(orbitSubrepresentation ρ v).apply_mem_toSubmodule k hy,rfl⟩
  rintro _ ⟨w,hw,rfl⟩
  have hw' : j (ρ k⁻¹ w) ∈ W :=
    ⟨_,(orbitSubrepresentation ρ v).apply_mem_toSubmodule k⁻¹ hw,rfl⟩
  have hp := (π k).inner_map_map (x - W.starProjection x) (j (ρ k⁻¹ w))
  rw [map_sub,hk,he,← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply] at hp
  exact hp.trans (W.starProjection_inner_eq_zero _ _ hw')

open _root_.MeasureTheory Global Automorphic
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation GeneralLinearGroupPoints GeneralLinearLocalChart
open ArchimedeanGL HarmonicAnalysis Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped _root_.CategoryTheory.MonObj Classical
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup kpLinearFactorsCuspidalComplete
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
private local instance (v : Global.FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr v)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r v
local notation "e" => adelicHomeomorph K (r+1)
local notation "ei" => infiniteHomeomorph K (r+1)
local notation "A" => AdelicGroupPoints K GLG
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r+1))

variable (S : KPLinearIndex K r)
local notation "X" => cuspidalRealizationClosure K r S.val
local notation "R" => kpLinearClosureAction S.val S.property
local notation "H" => (kpLinearFactors S).H
local notation "σ" => kpLinearInfiniteRepresentation S

open OperatorDeterminantSlice NumberField KPArchRadial

theorem sphericalAtInfinity_of_infiniteFactor (h : HasKPInfiniteSphericalVector σ) :
    IsCuspidalRealizationSphericalAtInfinity S.val := by
  obtain ⟨x,hx,hk⟩ := h
  obtain ⟨j,hj,hact⟩ := (kpLinearFactors S).chartedInfiniteOccurrence ei
  obtain ⟨χ, hχ, hSχ⟩ := cuspidalSplitCentreUnitaryCentralCharacter K r S.val S.property
  let b := OperatorDeterminantSlice.unitaryForm K (r + 1) S.val.realization (Nat.succ_ne_zero r)
    S.val.cuspidal χ hχ hSχ (memLp_cuspidal_toQuotient_band K S.val)
  have hb : ComputesBandInnerProduct S.val.realization b :=
    OperatorDeterminantSlice.unitaryForm_inner K (r + 1) S.val.realization (Nat.succ_ne_zero r)
      S.val.cuspidal χ hχ hSχ (memLp_cuspidal_toQuotient_band K S.val)
  obtain ⟨_, _, _, _, J, hJ, he⟩ := exists_canonicalRealizationCompletion K r S.val χ hχ hSχ b hb
    (hasPositiveDescent_of_isTrivialOnSplitCentre K r S.val S.property)
  obtain ⟨y,hy⟩ := (Set.ext_iff.mp hJ _).mpr (hj x)
  refine fixed_of_finite_orbits S.val.realization.compactRepresentation
    S.val.realization.compactRepresentation_isFiniteVector b.toHilbert b.toHilbert_injective
    b.denseRange_toHilbert b.completedCompactOperator b.completedCompactOperator_toHilbert y ?_ ?_
  · intro h
    exact hx (j.injective (by rw [← hy,h,map_zero,map_zero]))
  intro k
  apply J.injective
  have hia : (e).symm (AdelicGL.ofInfinite K (r+1) k.val) = ofInfinite K GLG ((ei).symm k.val) := by
    apply (e).injective
    rw [adelicHomeomorph_ofInfinite, ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
  refine (congrArg J ((adelicCompletion S.val χ hχ hSχ b hb).boundedCompatibility.2 k y).symm).trans
    ((he (AdelicGL.ofInfinite K (r+1) k.val) y).trans ?_)
  rw [hy,hia]
  exact (hact k.val x).symm.trans (congrArg j (hk k))

section Radial
open ArchimedeanUnitary Langlands.Archimedean
variable [IsTotallyComplex K]
private local instance : MeasurableSpace (InfiniteAdelicGL K (r+1)) := ArchimedeanGL.borelMeasurableSpace K (r+1)
private local instance : BorelSpace (InfiniteAdelicGL K (r+1)) := ArchimedeanGL.borelMeasurableSpace_borelSpace K (r+1)
private local instance : SecondCountableTopology (InfiniteAdelicGL K (r+1)) := infiniteGL_secondCountableTopology K (r+1)
omit [CompactSpace (AdeleQuotient K)] in
private theorem complex_compact (k : standardInfiniteCompact K (r+1)) (v : NumberField.InfinitePlace K) :
    complexCoordinates K (r+1) k.val v ∈ unitaryCompact ℂ (r+1) :=
  ((mem_standardInfiniteCompact_iff K (r+1) k.val).mp k.property).2 ⟨v, IsTotallyComplex.isComplex v⟩

omit [CompactSpace (AdeleQuotient K)] [IsTotallyComplex K] in
private theorem radial_fixed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : InfiniteAdelicGL K (r+1) →* (E →L[ℂ] E)) (hu : IsIrreducibleUnitaryRepresentation π)
    (a : SmoothCompactKernel K (r+1)) (T : E →L[ℂ] E)
    (ht : IsIntegratedOperator (leftHaarMeasure K (r+1)) π a T) (k : standardInfiniteCompact K (r+1))
    (ha : ∀ g, a.val.val (k.val*g) = a.val.val g) (x : E) : π k.val (T x) = T x := by
  have hn : ∀ y x, ‖π y x‖ = ‖x‖ := fun y x =>
    (LinearMap.norm_map_iff_inner_map_map (π y)).mpr (hu.1.2 y) x
  have hm : ∀ x, AEStronglyMeasurable (fun y => π y x) (leftHaarMeasure K (r+1)) := fun x =>
    (show Continuous (fun y => π y x) from
      hu.1.1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hi : Integrable a.val.val (leftHaarMeasure K (r+1)) :=
    (ArchimedeanGL.continuous K (r+1) a.val).integrable_of_hasCompactSupport a.property
  rw [ht x]
  exact integratedIsometricAction_leftFixed _ π hn hm a.val.val hi k.val ha x


def KPRadialSphericalStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] [CompactSpace (AdeleQuotient K)]
    (r n : ℕ) [NeZero n] [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
    (μC : Measure (GeneralLinear (r+1) ℂ)) [μC.IsHaarMeasure]
    (S : KPLinearIndex K r) (d : NumberField.InfinitePlace K → ℝ) (a : SmoothCompactKernel K (r+1)),
    (∀ x, a.val.val x = archLinearPower μC n d 0 x) → operatorTrace (kpLinearInfiniteOperator S a) ≠ 0 →
      IsCuspidalRealizationSphericalAtInfinity S.val

theorem kpRadialSpherical : KPRadialSphericalStatement := by
  intro K _ _ _ _ r n _ _ _ μC _ S d a ha ht
  apply sphericalAtInfinity_of_infiniteFactor S
  obtain ⟨x,hx⟩ : ∃ x, kpLinearInfiniteOperator S a x ≠ 0 := by
    by_contra! h
    exact ht (by rw [show kpLinearInfiniteOperator S a = 0 from ContinuousLinearMap.ext h]; exact operatorTrace_zero)
  refine ⟨_,hx,fun k => radial_fixed _ (kpLinearInfiniteRepresentation_irreducible S) a _
    (kpLinearInfiniteOperator_integrated S a) k ?_ x⟩
  intro g
  rw [ha,ha]
  exact (archLinearPower_invariant μC n d 0 k.val (complex_compact k) g).1
end Radial
end Langlands.KazhdanPatterson
