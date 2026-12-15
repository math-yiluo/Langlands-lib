import Langlands.Covering.KazhdanPatterson.KPLinearSplitMass

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation OperatorDeterminantSlice CompletionPadic
open Langlands.Unramified Langlands.Correspondence Langlands.Analysis.OperatorIdeals
open ArchimedeanUnitary ArchimedeanGL Set
open scoped Classical _root_.Topology _root_.InnerProductSpace
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

section
variable {F : Type*} [Field F] [NumberField F] {n : ℕ}
  [MeasurableSpace (InfiniteAdelicGL F n)] [BorelSpace (InfiniteAdelicGL F n)]
  (ν : Measure (InfiniteAdelicGL F n)) [ν.IsHaarMeasure] (D : KPArchFactors F n)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {π : InfiniteAdelicGL F n →* (E →L[ℂ] E)} {B : SmoothCompactKernel F n → (E →L[ℂ] E)}

local notation "G" => InfiniteAdelicGL F n

/-- A product of bumps on the two smooth factors detects any given nonzero vector. -/
theorem KPArchFactors.exists_integrated_bump_ne_zero (hπ : IsUnitaryRepresentation π)
    (hB : ∀ f, IsIntegratedOperator ν π f (B f)) {x : E} (hx : x ≠ 0) :
    ∃ φ ψ : KPArchBump F n, B (D.bump φ ψ).val x ≠ 0 := by
  have hc : Continuous (fun p : G × E => π p.1 p.2) := hπ.1
  have ho : Continuous (fun g : G => π g x) := hc.comp (continuous_id.prodMk continuous_const)
  let L := Complex.reCLM.comp (innerSL ℂ x |>.restrictScalars ℝ)
  have h1 : 0 < L (π 1 x) := by
    rw [map_one, one_apply_eq_self]
    change 0 < RCLike.re (inner ℂ x x)
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact pow_pos (norm_pos_iff.mpr hx) 2
  have hu : {p : G × G | 0 < L (π (p.1 * p.2) x)} ∈ 𝓝 ((1 : G), (1 : G)) := by
    apply (isOpen_lt continuous_const (L.continuous.comp (ho.comp continuous_mul))).mem_nhds
    change 0 < L (π (1 * 1) x)
    rwa [mul_one]
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hu
  obtain ⟨φ, hφ⟩ := exists_kpArchBump hU
  obtain ⟨ψ, hψ⟩ := exists_kpArchBump hV
  let θ := D.bump φ ψ
  let f := fun g : G => θ.val.val.val g • π g x
  have hfc : Continuous f := (ArchimedeanGL.continuous F n θ.val.val).smul ho
  have hfi : Integrable f ν := hfc.integrable_of_hasCompactSupport θ.val.property.smul_right
  have hL (g : G) : L (f g) = ‖θ.val.val.val g‖ * L (π g x) := by
    unfold f
    conv_lhs => rw [θ.property.1 g, Complex.coe_smul, map_smul, smul_eq_mul]
  have hpos : 0 < ∫ g, L (f g) ∂ν := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := 1) (L.continuous.comp hfc)
      (L.integrable_comp hfi) (fun g => ?_) ?_
    · change 0 ≤ L (f g)
      rw [hL]
      by_cases hg : θ.val.val.val g = 0
      · simp [hg]
      change φ.val.val.val (D.p g) * ψ.val.val.val (D.q g) ≠ 0 at hg
      have hp₁ : D.p g ∈ U := @hφ (D.p g) (show φ.val.val.val (D.p g) ≠ 0 from left_ne_zero_of_mul hg)
      have hp₂ : D.q g ∈ V := @hψ (D.q g) (show ψ.val.val.val (D.q g) ≠ 0 from right_ne_zero_of_mul hg)
      have hp := @hUV (D.p g, D.q g) ⟨hp₁, hp₂⟩
      change 0 < L (π (D.p g * D.q g) x) at hp
      rw [D.mul_eq] at hp
      exact mul_nonneg (norm_nonneg _) hp.le
    · rw [hL]
      exact (mul_pos (norm_pos_iff.mpr θ.property.2) h1).ne'
  refine ⟨φ, ψ, fun he => hpos.ne' ?_⟩
  refine (L.integral_comp_comm hfi).trans ?_
  change B θ.val x = 0 at he
  rw [hB θ.val x] at he
  exact (congrArg L he).trans (map_zero L)

end

attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity RestrictedTensor
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option maxHeartbeats 6000000
set_option quotPrecheck false
set_option Elab.async false
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  (S : CuspidalOperatorRealization K r) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
attribute [local instance] closureComplete sphericalComplete
variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (ν : Measure (InfiniteAdelicGL K (r+1))) [ν.IsHaarMeasure]

local notation "A" => integratedKernel ν (kpLinearArchAction S hS) (kpLinearArchAction_unitary S hS)
local notation "hA" => integratedKernel_isIntegratedOperator ν (kpLinearArchAction S hS)
  (kpLinearArchAction_unitary S hS)

variable (V : Finset (Global.FinitePlace K))
local notation "Q" => kpLinearSphericalProjection S hS V
variable (E : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (NumberField.HeightOneSpectrum.adicAbv K w).Completion)
  (hE : ∀ w, Continuous (E w) ∧ Continuous (E w).symm)

local notation "G₀" => fun w : V => GeneralLinear (r + 1)
  (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion
local notation "ι₀" => fun w : V => kpLinearTestPlace w.val (E w.val) r
local notation "hc₀" => fun w : V => kpLinearTestPlace_continuous S hS w.val (E w.val) (hE w.val)

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

open Langlands.HarmonicAnalysis
open scoped Classical
variable [∀ w : V, MeasurableSpace (GeneralLinear (r + 1) (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion)]
  [∀ w : V, BorelSpace (GeneralLinear (r + 1) (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion)]
  (m : ∀ w : V, Measure (GeneralLinear (r + 1) (NumberField.HeightOneSpectrum.adicAbv K w.val).Completion))
  [∀ w, (m w).IsHaarMeasure]

local notation "T" => kpLinearClosureTestProduct S hS V E hE m

/-- The projected square of a test with specified first and complementary bumps. -/
def kpLinearSplitSquare (D : KPArchFactors K (r+1)) (α β : KPArchBump K (r+1)) :=
  kpLinearArchSquare S hS ν V (D.bump α β).val

/-- Finite tests can detect the square of a product bump on a nonzero spherical projection. -/
theorem exists_kpLinearSplit_trace_ne_zero (D : KPArchFactors K (r+1)) (hne : Q ≠ 0) :
    ∃ α β : KPArchBump K (r+1), ∃ f,
      operatorTrace (T f ∘L kpLinearSplitSquare S hS ν V D α β) ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, Q x ≠ 0 := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  obtain ⟨α, β, hφ⟩ := D.exists_integrated_bump_ne_zero ν (kpLinearArchAction_unitary S hS) hA hx
  let φ := (D.bump α β).val
  have hB : A φ * Q ≠ 0 := fun h => hφ (DFunLike.congr_fun h x)
  have hct (f : ∀ w, SchwartzBruhat ((G₀) w)) : IsTraceClass (T f ∘L (A φ * Q)) := by
    have ht : Commute (A φ) (T f) := kpFiniteTestProduct_comm (G := G₀) m (kpLinearClosureAction S hS)
      ι₀ (kpLinearClosureAction_norm S hS) hc₀ f (A φ) (fun p g =>
        (kpLinearArchKernel_comm S hS ν φ p.val (Matrix.GeneralLinearGroup.map (E p.val).symm.toRingHom g)).eq)
    change IsTraceClass (T f * (A φ * Q))
    rw [← mul_assoc, ht.symm.eq, mul_assoc]
    exact isTraceClass_postcomp _ _ (kpLinearSphericalTest_traceClass S hS V E hE m f)
  have hcomm (p q : V) (hpq : p ≠ q) (g : (G₀) p) (h : (G₀) q) :
      kpLinearClosureAction S hS ((ι₀) p g) ∘L kpLinearClosureAction S hS ((ι₀) q h) =
      kpLinearClosureAction S hS ((ι₀) q h) ∘L kpLinearClosureAction S hS ((ι₀) p g) :=
    ofPlace_act_comm (F := K) (G := GLG) (π := kpLinearClosureAction S hS)
      p.val q.val (fun he => hpq (Subtype.ext he))
      ((localGLEquiv K (r+1) (.inr p.val)).symm (Matrix.GeneralLinearGroup.map (E p.val).symm.toRingHom g))
      ((localGLEquiv K (r+1) (.inr q.val)).symm (Matrix.GeneralLinearGroup.map (E q.val).symm.toRingHom h))
  refine ⟨α, β, ?_⟩
  rw [kpLinearSplitSquare, kpLinearArchSquare_eq]
  refine exists_kpFiniteTestProduct_trace_ne_zero (G := G₀) m (kpLinearClosureAction S hS)
    ι₀ (kpLinearClosureAction_norm S hS) hc₀ hcomm (A φ * Q) ?_ hB hct
  intro p g
  let d := Matrix.GeneralLinearGroup.map (E p.val).symm.toRingHom g
  have hQ : Commute Q (kpLinearClosureAction S hS (kpLinearPlaceMap K r p.val d)) :=
    kpLinearSphericalProjection_comm S hS V p.val p.property d
  exact ((kpLinearArchKernel_comm S hS ν φ p.val d).mul_left hQ).eq

end Langlands.KazhdanPatterson
