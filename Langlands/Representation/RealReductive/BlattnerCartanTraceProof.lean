import Langlands.Representation.RealReductive.BlattnerCartanTraceStatement
import Langlands.Representation.RealReductive.CompactCartanNoncompactDenominatorProof
import Langlands.Representation.RealReductive.CompactCartanTraceDistributionProof
import Langlands.Representation.RealReductive.PositivePartitionCancellationProof
import Langlands.Representation.RealReductive.CompactCartanWeylTransport
import Langlands.Representation.RealReductive.CompactCentreDiscreteSeriesParameters
import Langlands.Representation.RealReductive.CompactCartanDominantParameter
import Langlands.Representation.RealReductive.CompactCartanTensorExpansion
import Langlands.Representation.RealReductive.CartanZeroDominantParameter
import Langlands.Representation.RealReductive.ConnectedCompactCartan
import Langlands.Representation.RealReductive.CompactCartanExponentialProof
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section

set_option autoImplicit false

universe u v w

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open RealReductiveGroup MeasureTheory
open scoped ContDiff

namespace BlattnerTrace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {P : Set (𝔱 →ₗ[ℝ] ℂ)}

local notation "V" => (𝔱 →ₗ[ℝ] ℂ)
local notation "W" => R.compactWeylGroup 𝔱
local notation "M" => weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱)
local notation "C" => R.compactPositiveRoots P

private theorem integral_diff (h𝔱 : R.IsCompactCartan 𝔱) {Q : Set V}
    (hP : R.IsPositiveSystem 𝔱 P) (hQ : R.IsPositiveSystem 𝔱 Q) :
    R.IsAnalyticallyIntegral 𝔱 (rho Q - rho P) := by
  classical
  obtain ⟨X, hX, rfl⟩ := hP
  obtain ⟨Y, hY, rfl⟩ := hQ
  have hp := R.isCartanPositiveSystem_compactCartanPositiveFinset h𝔱 hX
  have hq := R.isCartanPositiveSystem_compactCartanPositiveFinset h𝔱 hY
  rw [← R.coe_compactCartanPositiveFinset h𝔱 X, ← R.coe_compactCartanPositiveFinset h𝔱 Y,
    R.rho_coe_finset_eq_rhoFunctional, R.rho_coe_finset_eq_rhoFunctional,
    rhoFunctional_sub_eq_sum_sdiff hp hq]
  exact (R.analyticallyIntegralForms 𝔱).sum_mem fun _ h =>
    R.isAnalyticallyIntegral_of_isRoot h𝔱 (hq.isCartanRoot (Finset.mem_sdiff.mp h).1)

private theorem integral_shift (h𝔱 : R.IsCompactCartan 𝔱) (hP : R.IsPositiveSystem 𝔱 P)
    {lam : V} (hi : R.IsAnalyticallyIntegral 𝔱 (lam - rho P))
    (n : M) (hn : ∀ X ∈ 𝔱, R.adjoint (n : G)⁻¹ X ∈ 𝔱) :
    R.IsAnalyticallyIntegral 𝔱 (R.weylAct 𝔱 n hn lam - rho P) := by
  have h := R.conjSubalgebra_eq_of_compactCartanWeylNormalizer h𝔱 n
  rw [R.weylAct_eq_cartanConjForms hn h]
  have i₁ := R.isAnalyticallyIntegral_cartanConjForms h hi
  have i₂ := integral_diff R h𝔱 hP (R.isPositiveSystem_cartanConjForms h hP)
  rw [R.rho_cartanConjForms] at i₂
  rw [map_sub] at i₁
  rw [← sub_add_sub_cancel _ (R.cartanConjForms h (rho P))]
  exact (R.analyticallyIntegralForms 𝔱).add_mem i₁ i₂

private theorem integral_part (h𝔱 : R.IsCompactCartan 𝔱) (hP : R.IsPositiveSystem 𝔱 P)
    {β : V} (hp : blattnerPartitions (P \ C) β ≠ 0) : R.IsAnalyticallyIntegral 𝔱 β := by
  obtain ⟨m, hm, rfl⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hp)).1
  exact (R.analyticallyIntegralForms 𝔱).multiset_sum_mem m fun α h =>
    R.isAnalyticallyIntegral_of_isRoot h𝔱 (IsPositiveSystem.isRoot R 𝔱 hP (hm α h).1)

private theorem integral_of_part (h𝔱 : R.IsCompactCartan 𝔱) (hP : R.IsPositiveSystem 𝔱 P)
    {b ν β : V} (hb : R.IsCompactCartanDominantIntegralWeight 𝔱 P b)
    (hp : blattnerPartitions (P \ C) β ≠ 0) (n : M) (hn : ∀ X ∈ 𝔱, R.adjoint (n : G)⁻¹ X ∈ 𝔱)
    (he : R.weylAct 𝔱 n hn (β + (b + rho C)) = ν + rho C) :
    R.IsAnalyticallyIntegral 𝔱 ν := by
  obtain ⟨L, hL, heq, _⟩ := R.exists_compactWeylDifference h𝔱 hP hb n hn
  have h := R.conjSubalgebra_eq_of_compactCartanWeylNormalizer h𝔱 n
  rw [R.weylAct_eq_cartanConjForms hn h, map_add] at he
  rw [R.weylAct_eq_cartanConjForms hn h] at heq
  have he' : ν = R.cartanConjForms h β + b - L.sum := by
    apply add_right_cancel (b := rho C)
    rw [← he, eq_sub_iff_add_eq.mpr heq.symm]
    abel
  rw [he']
  exact (R.analyticallyIntegralForms 𝔱).sub_mem ((R.analyticallyIntegralForms 𝔱).add_mem
    (R.isAnalyticallyIntegral_cartanConjForms h (integral_part R h𝔱 hP hp)) hb.2)
    ((R.analyticallyIntegralForms 𝔱).list_sum_mem fun α hα =>
      R.isAnalyticallyIntegral_of_isRoot h𝔱 (IsPositiveSystem.isRoot R 𝔱 hP (hL α hα).1))


private theorem action_laws {act : W → V → V} {sgn : W → ℤ} (h𝔱 : R.IsCompactCartan 𝔱)
    (ha : ∀ (n : M) (hn : ∀ X ∈ 𝔱.toSubmodule, R.adjoint (n : G) X ∈ 𝔱.toSubmodule)
        (hn' : ∀ X ∈ 𝔱, R.adjoint (n : G)⁻¹ X ∈ 𝔱),
        act (QuotientGroup.mk n) = R.weylAct 𝔱 n hn' ∧
        (sgn (QuotientGroup.mk n) : ℝ) = LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn)) :
    (∀ ν, act 1 ν = ν) ∧ (∀ s t ν, act (s * t) ν = act s (act t ν)) ∧
      (∀ s t, sgn (s * t) = sgn s * sgn t) ∧ (∀ s, sgn s⁻¹ = sgn s) := by
  have hd := (compactCartanCharacterData R 𝔱 h𝔱).2.1
  let T (n : M) := (R.adjoint (n : G)).toLinearMap.restrict (hd n n.property)
  have rep (n : M) := ha n (hd n n.property) (hd _ ((M).inv_mem n.property))
  have h1 : T 1 = LinearMap.id := by ext X; simp [T]
  have hmul (n m : M) : T (n * m) = (T n).comp (T m) := by ext X; simp [T]
  have hs : sgn 1 = 1 := by
    have h : (sgn 1 : ℝ) = (T 1).det := (rep 1).2
    rw [h1, LinearMap.det_id] at h
    exact_mod_cast h
  have hm (s t : W) : sgn (s * t) = sgn s * sgn t := by
    refine QuotientGroup.induction_on s fun n => ?_
    refine QuotientGroup.induction_on t fun m => ?_
    apply Int.cast_injective (α := ℝ)
    change (sgn (QuotientGroup.mk (n * m)) : ℝ) = _
    rw [Int.cast_mul, (rep n).2, (rep m).2, (rep (n*m)).2]
    exact (congrArg LinearMap.det (hmul n m)).trans (LinearMap.det_comp _ _)
  refine ⟨?_, ?_, hm, ?_⟩
  · intro ν
    change act (QuotientGroup.mk (1 : M)) ν = _
    rw [(rep 1).1]
    ext X
    rw [R.weylAct_apply]
    exact congrArg ν (Subtype.ext (by simp))
  · intro s t ν
    refine QuotientGroup.induction_on s fun n => ?_
    refine QuotientGroup.induction_on t fun m => ?_
    change act (QuotientGroup.mk (n * m)) ν = _
    rw [(rep n).1, (rep m).1, (rep (n*m)).1]
    ext X
    simp only [weylAct_apply]
    exact congrArg ν (Subtype.ext (by simp))
  · intro s
    have e : sgn s * sgn s⁻¹ = 1 := by rw [← hm, mul_inv_cancel, hs]
    rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ e) with h|h <;> simp [h] at e ⊢ <;> omega

section Expansion

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (dx : Measure E) [dx.IsAddHaarMeasure]

local notation "F" => (E →ₗ[ℝ] ℂ)

private theorem expansion (S : Finset F) (T : E →ₗ[ℝ] E)
    (hr : ∀ α ∈ S, ∀ X, (α (T X)).re = 0) (hp : ∃ H, ∀ α ∈ S, 0 < (α (T H)).im)
    (e : F ≃ F) (γ : F) (ε : ℂ) (D : E → ℂ)
    (he : ∀ (ν : F) (X : E), D X * Complex.exp (ν X) =
      (ε * Complex.exp (γ X)) * (∏ α ∈ S, (1 - Complex.exp (α (T X)))) *
        Complex.exp (e ν (T X)))
    {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    HasSum (fun ν : F =>
      (Nat.card {m : Multiset F // (∀ α ∈ m, α ∈ S) ∧ m.sum = e ν} : ℂ) *
        ∫ X, (f X * D X) * Complex.exp (ν X) ∂dx)
      (ε * ∫ X, f X * Complex.exp (γ X) ∂dx) := by
  let g := fun X => ε * (f X * Complex.exp (γ X))
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul (hf.mul γ.toContinuousLinearMap.contDiff.cexp)
  have hgc : HasCompactSupport g := hc.mul_right.mul_left
  have h := positivePartitionCancellation E dx inferInstance S T hr hp g hg hgc
  rw [← integral_const_mul]
  refine (e.hasSum_iff.mpr h).congr_fun fun ν => ?_
  simp only [Function.comp_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards with X
  dsimp only [g]
  rw [mul_assoc (f X) (D X), he]
  ring

end Expansion

section Tests
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (dx : Measure E) [dx.IsAddHaarMeasure]

private theorem unique_tests {U : Set E} (hU : IsOpen U) {a b : E → ℂ}
    (ha : ContinuousOn a U) (hb : ContinuousOn b U)
    (he : ∀ f : E → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∫ X, f X * a X ∂dx) = ∫ X, f X * b X ∂dx) : Set.EqOn a b U := by
  have hz : Set.EqOn (a - b) (fun _ => 0) U := by
    refine Measure.eqOn_open_of_ae_eq (μ := dx) ?_ hU (ha.sub hb) continuousOn_const
    apply (ae_restrict_iff' hU.measurableSet).mpr
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((ha.sub hb).locallyIntegrableOn hU.measurableSet)
    intro g hg hc hs
    let f := fun X => (g X : ℂ)
    have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hg
    have hfc : HasCompactSupport f := hc.comp_left (g := Complex.ofReal) rfl
    have hfs : tsupport f ⊆ U := by simpa [f, tsupport, Function.support] using hs
    have hi (c : E → ℂ) (h : ContinuousOn c U) : Integrable (fun X => f X * c X) dx := by
      have hc' := (hf.continuous.continuousOn.mul (h.mono hfs)).integrableOn_compact
        (μ := dx) hfc.isCompact
      exact (integrableOn_iff_integrable_of_support_subset (fun x hx =>
        subset_tsupport f (left_ne_zero_of_mul hx))).mp hc'
    simp only [Pi.sub_apply, Complex.real_smul, mul_sub]
    rw [integral_sub (hi a ha) (hi b hb), he f hf hfc hfs, sub_self]
  exact fun _ hx => sub_eq_zero.mp (hz hx)

end Tests

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

local notation "N" => (P \ C)
local notation "q" => ((Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2)

private theorem expansion_one (h𝔱 : R.IsCompactCartan 𝔱) (hP : R.IsPositiveSystem 𝔱 P)
    [MeasurableSpace 𝔱] [BorelSpace 𝔱] (dx : Measure 𝔱) [dx.IsAddHaarMeasure]
    (lam : V) (act : W → V → V) (h1 : ∀ ν, act 1 ν = ν)
    (hm : ∀ s t ν, act (s * t) ν = act s (act t ν)) (s : W)
    (T : 𝔱 →ₗ[ℝ] 𝔱) (hT : Function.Surjective T)
    (hw : ∀ ν X, act s⁻¹ ν X = ν (T X))
    (hden : ∀ X, (∏ᶠ α ∈ N, (1 - Complex.exp (α (T X)))) =
      (-1 : ℂ) ^ q * Complex.exp ((rho P - rho C) X + (rho P - rho C) (T X)) *
        ∏ᶠ α ∈ N, (1 - Complex.exp (-α X)))
    {f : 𝔱 → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    HasSum (fun ν : V =>
      (blattnerPartitions N (act s (ν + rho C) - (lam + (rho P - rho C))) : ℂ) *
        ∫ X, (f X * ∏ᶠ α ∈ N, (1 - Complex.exp (-α X))) * Complex.exp (ν X) ∂dx)
      ((-1 : ℂ) ^ q * ∫ X, f X * Complex.exp ((act s⁻¹ lam - rho P) X) ∂dx) := by
  classical
  have hN : (N).Finite := (compactCartanCharacterData R 𝔱 h𝔱).2.2.1.subset
    fun _ h => IsPositiveSystem.isRoot R 𝔱 hP h.1
  let B := lam + (rho P - rho C)
  let e : V ≃ V := {
    toFun ν := act s (ν + rho C) - B
    invFun β := act s⁻¹ (β + B) - rho C
    left_inv ν := by dsimp only; rw [sub_add_cancel, ← hm, inv_mul_cancel, h1, add_sub_cancel_right]
    right_inv β := by dsimp only; rw [sub_add_cancel, ← hm, mul_inv_cancel, h1, add_sub_cancel_right] }
  have hr (α) (hα : α ∈ hN.toFinset) (X : 𝔱) : (α (T X)).re = 0 :=
    (compactCartanRootNegation R 𝔱 h𝔱 α
      (IsPositiveSystem.isRoot R 𝔱 hP (hN.mem_toFinset.mp hα).1)).1 _
  have hp : ∃ H, ∀ α ∈ hN.toFinset, 0 < (α (T H)).im := by
    obtain ⟨X, _, hx⟩ := hP
    obtain ⟨H, rfl⟩ := hT X
    refine ⟨H, fun α ha => ?_⟩
    have hα : α ∈ P := (hN.mem_toFinset.mp ha).1
    rw [hx] at hα
    exact hα.2
  let D := fun X : 𝔱 => ∏ᶠ α ∈ N, (1 - Complex.exp (-α X))
  have he (ν : V) (X : 𝔱) : D X * Complex.exp (ν X) =
      ((-1 : ℂ) ^ q * Complex.exp ((act s⁻¹ lam - rho P) X)) *
        (∏ α ∈ hN.toFinset, (1 - Complex.exp (α (T X)))) * Complex.exp (e ν (T X)) := by
    have he' : act s (ν + rho C) (T X) = (ν + rho C) X := by
      rw [← hw, ← hm, inv_mul_cancel, h1]
    have sign : ((-1 : ℂ) ^ q) * (-1) ^ q = 1 := by rw [← mul_pow]; simp
    rw [← finprod_mem_eq_finite_toFinset_prod _ hN, hden]
    change D X * Complex.exp (ν X) = _ * (_ * D X) * Complex.exp ((act s (ν + rho C) - B) (T X))
    dsimp only [B]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, hw, he']
    generalize (-1 : ℂ) ^ q = z at sign ⊢
    rw [show ∀ x y d u : ℂ, z * x * (z * y * d) * u = d * (x * y * u) from
        fun x y d u => by linear_combination x*y*d*u*sign, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    ring
  have H := expansion dx hN.toFinset T hr hp e _ _ D he hf hc
  simpa only [Set.Finite.mem_toFinset, blattnerPartitions, e, B, D, Equiv.coe_fn_mk] using H

private theorem integrate_sum {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (dx : Measure E)
    [dx.IsAddHaarMeasure] {ι : Type v} [Fintype ι] (z : ℂ) (a : ι → ℂ) (γ : ι → E →ₗ[ℝ] ℂ)
    {f : E → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∫ X, f X * (z * ∑ i, a i * Complex.exp (γ i X)) ∂dx =
      ∑ i, a i * (z * ∫ X, f X * Complex.exp (γ i X) ∂dx) := by
  have he (X : E) : f X * (z * ∑ i, a i * Complex.exp (γ i X)) =
      ∑ i, a i * (z * (f X * Complex.exp (γ i X))) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro i _
    have h := (hf.mul (γ i).continuous_of_finiteDimensional.cexp).integrable_of_hasCompactSupport
      (μ := dx) hc.mul_right
    exact (h.const_mul z).const_mul _

private theorem continuous_prod (S : Set V) (hs : S.Finite) :
    Continuous (fun X : 𝔱 => ∏ᶠ α ∈ S, (1 - Complex.exp (-α X))) := by
  simp_rw [finprod_mem_eq_finite_toFinset_prod _ hs]
  exact continuous_finsetProd _ fun α _ => continuous_const.sub
    (α.continuous_of_finiteDimensional.neg.cexp)

set_option maxHeartbeats 1000000 in
private theorem slice_formula (h𝔱 : R.IsCompactCartan 𝔱) (hP : R.IsPositiveSystem 𝔱 P)
    [MeasurableSpace 𝔱] [BorelSpace 𝔱] (dx : Measure 𝔱) [dx.IsAddHaarMeasure] [Fintype W]
    (lam : V) (act : W → V → V) (sgn : W → ℤ) (hs : ∀ s, sgn s⁻¹ = sgn s)
    (h1 : ∀ ν, act 1 ν = ν) (hm : ∀ s t ν, act (s * t) ν = act s (act t ν))
    (hden : ∀ s : W, ∃ T : 𝔱 →ₗ[ℝ] 𝔱, Function.Surjective T ∧ (∀ ν X, act s ν X = ν (T X)) ∧
      ∀ X, (∏ᶠ α ∈ N, (1 - Complex.exp (α (T X)))) =
        (-1 : ℂ) ^ q * Complex.exp ((rho P - rho C) X + (rho P - rho C) (T X)) *
          ∏ᶠ α ∈ N, (1 - Complex.exp (-α X)))
    (U : Set 𝔱) (ho : IsOpen U) (θ : 𝔱 → ℂ) (hθ : ContinuousOn θ U)
    (hd : ∀ f : 𝔱 → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
      let a := fun ν : V => (∑ s : W, (sgn s : ℂ) *
        (blattnerPartitions N (act s (ν + rho C) - (lam + (rho P - rho C))) : ℂ)) *
        ∫ X, f X * Complex.exp (ν X) ∂dx
      Summable a → HasSum a (∫ X, f X * θ X * ∏ᶠ α ∈ C, (1 - Complex.exp (-α X)) ∂dx)) :
    Set.EqOn (fun X => θ X * ∏ᶠ α ∈ P, (1 - Complex.exp (-α X)))
      (fun X => (-1 : ℂ) ^ q * ∑ s : W, (sgn s : ℂ) * Complex.exp ((act s lam - rho P) X)) U := by
  classical
  have hfin : P.Finite := (compactCartanCharacterData R 𝔱 h𝔱).2.2.1.subset
    fun _ h => IsPositiveSystem.isRoot R 𝔱 hP h
  have hn : (N).Finite := hfin.subset Set.sdiff_subset
  refine unique_tests dx ho (hθ.mul (continuous_prod R P hfin).continuousOn)
    (continuous_const.mul (continuous_finsetSum _ fun s _ => continuous_const.mul
      (act s lam - rho P).continuous_of_finiteDimensional.cexp)).continuousOn ?_
  intro f hf hc hu
  let D := fun X : 𝔱 => ∏ᶠ α ∈ N, (1 - Complex.exp (-α X))
  let g := fun X => f X * D X
  let a := fun s : W => fun ν : V => (sgn s : ℂ) *
    ((blattnerPartitions N (act s (ν + rho C) - (lam + (rho P - rho C))) : ℂ) *
      ∫ X, g X * Complex.exp (ν X) ∂dx)
  let b := fun s : W => (sgn s : ℂ) * ((-1 : ℂ) ^ q *
    ∫ X, f X * Complex.exp ((act s lam - rho P) X) ∂dx)
  have he (s : W) : HasSum (a s) (b s⁻¹) := by
    obtain ⟨T, ht, hw, hd'⟩ := hden s⁻¹
    dsimp only [b]
    rw [hs]
    exact (expansion_one R h𝔱 hP dx lam act h1 hm s T ht hw hd' hf hc).mul_left _
  have H := hasSum_sum (s := Finset.univ) (f := a) (a := fun s => b s⁻¹) (fun s _ => he s)
  rw [show (∑ s, b s⁻¹) = ∑ s, b s from Equiv.sum_comp (Equiv.inv W) b] at H
  specialize hd g (hf.continuous.mul (continuous_prod R N hn)) hc.mul_right
    (Set.Subset.trans tsupport_mul_subset_left hu)
  dsimp only at hd
  simp only [Finset.sum_mul, mul_assoc] at hd
  dsimp only [a] at H
  have eq := (hd H.summable).unique H
  rw [integrate_sum dx _ (fun s => (sgn s : ℂ)) (fun s => act s lam - rho P) hf.continuous hc]
  refine Eq.trans ?_ eq
  apply integral_congr_ae
  filter_upwards with X
  rw [← finprod_mem_mul_sdiff (show C ⊆ P from fun _ h => h.1) hfin]
  dsimp only [g, D]
  ring

private theorem descent (h𝔱 : R.IsCompactCartan 𝔱) {lam : V}
    (hP : R.IsPositiveSystem 𝔱 (R.positiveRootsOfForm 𝔱 lam))
    (hi : R.IsAnalyticallyIntegral 𝔱 (lam - rho (R.positiveRootsOfForm 𝔱 lam)))
    [Fintype W] (act : W → V → V) (sgn : W → ℤ)
    (ha : ∀ (n : M) (hn : ∀ X ∈ 𝔱.toSubmodule, R.adjoint (n : G) X ∈ 𝔱.toSubmodule)
        (hn' : ∀ X ∈ 𝔱, R.adjoint (n : G)⁻¹ X ∈ 𝔱),
        act (QuotientGroup.mk n) = R.weylAct 𝔱 n hn' ∧
        (sgn (QuotientGroup.mk n) : ℝ) = LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn))
    {Θ : R.zeroGroup → ℂ} {θ : 𝔱 → ℂ}
    (hθ : ∀ (X : 𝔱) (g : R.zeroGroup), (g : G) = R.exp X → θ X = Θ g)
    (hs : ∀ X : 𝔱, R.IsRegular (R.exp (X : R.lieAlgebra)) →
      θ X * (∏ᶠ α ∈ R.positiveRootsOfForm 𝔱 lam, (1 - Complex.exp (-α X))) =
        (-1 : ℂ) ^ q * ∑ s : W, (sgn s : ℂ) *
          Complex.exp ((act s lam - rho (R.positiveRootsOfForm 𝔱 lam)) X)) :
    R.IsDiscreteSeriesCharacterFormula 𝔱 lam Θ := by
  classical
  let Δ := R.positiveRootsOfForm 𝔱 lam
  have hd := (compactCartanCharacterData R 𝔱 h𝔱).2.1
  have hi' (s : W) : R.IsAnalyticallyIntegral 𝔱 (act s lam - rho Δ) := by
    refine QuotientGroup.induction_on s fun n => ?_
    rw [(ha n (hd _ n.property) (hd _ ((M).inv_mem n.property))).1]
    exact integral_shift R h𝔱 hP hi n _
  choose ξ hξ hξ' using hi'
  have hz (α : V) : ∃ ζ : R.compactCartanSubgroup 𝔱 →* ℂˣ,
      α ∈ Δ → R.IsCharacterDifferential 𝔱 ζ (-α) := by
    by_cases h : α ∈ Δ
    · obtain ⟨ζ, _, hζ⟩ := R.isAnalyticallyIntegral_of_isRoot h𝔱
        (compactCartanRootNegation R 𝔱 h𝔱 α h.1).2
      exact ⟨ζ, fun _ => hζ⟩
    · exact ⟨1, fun h' => (h h').elim⟩
  choose ζ hζ using hz
  refine ⟨ξ, fun s => (sgn s : ℂ), ζ, hξ, ?_, ?_, ?_⟩
  · intro n hn hn'
    obtain ⟨he, he'⟩ := ha n hn hn'
    rw [← he, ← he', Complex.ofReal_intCast]
    exact ⟨hξ' _, rfl⟩
  · intro α hα b Y hY
    obtain ⟨X,hX⟩ := compactCartanExponential R 𝔱 h𝔱 b
    rw [hζ α hα X b hX.symm, ← hX]
    exact R.complexAdjoint_exp_apply_of_lie_eq_smul ((R.mem_rootSpace 𝔱).mp hY X)
  · intro g hg hr
    let b : R.compactCartanSubgroup 𝔱 := ⟨g, hg⟩
    obtain ⟨X,hX⟩ := compactCartanExponential R 𝔱 h𝔱 b
    have hb : (g : G) = R.exp X := hX.symm
    specialize hs X (hb ▸ hr)
    rw [← hθ X g hb, finsum_eq_sum_of_fintype]
    refine Eq.trans ?_ (hs.trans ?_)
    · congr 1
      refine finprod_mem_congr rfl fun α hα => ?_
      rw [hζ α hα X ⟨g, hg⟩ hb, LinearMap.neg_apply]
    · congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hξ' s X ⟨g, hg⟩ hb]

set_option maxHeartbeats 1500000 in
private theorem assemble (hdist : CompactCartanTraceDistributionStatement.{u,v,w} R) :
    BlattnerCartanTraceStatement.{u,v,w} R := by
  classical
  intro hconn t ht lam hhc hreg _ _ μ hμ π hirr hu ρ d hmod hspec Θ hΘ
  let Δ := R.positiveRootsOfForm t lam
  let K := R.compactPositiveRoots Δ
  let B := lam + (rho Δ - rho K)
  let b := lam + rho Δ - (2 : ℝ) • rho K
  let L := R.compactWeylGroup t
  let J := weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup t)
  have hd := compactCartanCharacterData R t ht
  have hΔ : R.IsPositiveSystem t Δ := hd.2.2.2.1 lam hreg
  have hi := R.isAnalyticallyIntegral_sub_rho_positiveRootsOfForm ht
    (compactCartanCharacterData R) (compactCartanRootNegation R) hreg hhc
  have hb : R.IsCompactCartanDominantIntegralWeight t Δ b := by
    have h := R.isCompactCartanDominantIntegralWeight_via_identityComponent ht hΔ
      (fun _ h => h.2.le) hi (fun α _ hα => hreg α hα.1)
    simpa only [compactCartanLowestKTypeWeight, two_nsmul, two_smul, b, K] using h
  have hshift : b + rho K = B := by dsimp only [b,B]; rw [two_smul]; abel
  obtain ⟨act, sgn, ha, hmult⟩ := hspec
  obtain ⟨h1,hm,hmul,hs⟩ := action_laws R ht ha
  let : Finite L := R.finite_compactWeylGroup_of_isCompactCartan ht
  let : Fintype L := Fintype.ofFinite L
  let m := fun ν : t →ₗ[ℝ] ℂ => ∑ s : L, (sgn s : ℂ) *
    (blattnerPartitions (Δ \ K) (act s (ν + rho K) - B) : ℂ)
  have hz (ν : t →ₗ[ℝ] ℂ) (hν : ¬ R.IsAnalyticallyIntegral t ν) : m ν = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    by_cases hp : blattnerPartitions (Δ \ K) (act s (ν + rho K) - B) = 0
    · rw [hp, Nat.cast_zero, mul_zero]
    exfalso
    let n : J := Quotient.out (s⁻¹ : L)
    have he : (QuotientGroup.mk n : L) = s⁻¹ := QuotientGroup.out_eq' s⁻¹
    have hn := hd.2.1 _ (J.inv_mem n.property)
    apply hν
    refine integral_of_part R ht hΔ hb hp n hn ?_
    rw [← (ha n (hd.2.1 n n.property) hn).1, he, hshift, sub_add_cancel, ← hm, inv_mul_cancel, h1]
  have hdom (ν : t →ₗ[ℝ] ℂ) (hν : R.IsCompactCartanDominantIntegralWeight t Δ ν) :
      m ν = (Module.finrank ℂ (R.compactCartanHighestWeightSpace K d ν) : ℂ) := by
    have he := (hmult ν).2.2 hν
    rw [finsum_eq_sum_of_fintype] at he
    simpa only [m, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using congrArg (Int.cast : ℤ → ℂ) he.symm
  have halt (n : J) (hn : ∀ X ∈ t.toSubmodule, R.adjoint (n : G) X ∈ t.toSubmodule)
      (hn' : ∀ X ∈ t, R.adjoint (n : G)⁻¹ X ∈ t) (ν : t →ₗ[ℝ] ℂ) :
      m (R.weylAct t n hn' (ν + rho K) - rho K) =
        ((LinearMap.det ((R.adjoint (n : G)).toLinearMap.restrict hn) : ℝ) : ℂ) * m ν := by
    obtain ⟨hact,hsgn⟩ := ha n hn hn'
    let z : L := QuotientGroup.mk n
    rw [← hact, ← hsgn, Complex.ofReal_intCast]
    dsimp only [m]
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulRight z⁻¹) (fun s : L => (sgn s : ℂ) *
      (blattnerPartitions (Δ \ K) (act s (act z (ν + rho K) - rho K + rho K) - B) : ℂ))]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Equiv.coe_mulRight, sub_add_cancel, ← hm, inv_mul_cancel_right, hmul, hs, Int.cast_mul]
    ring
  let j : t → R.zeroGroup := fun X => ⟨R.exp (X : R.lieAlgebra), by
    rw [R.zeroGroup_eq_top_of_isCompactCartan ht]; trivial⟩
  let θ := Θ ∘ j
  have hθ (X : t) (g : R.zeroGroup) (he : (g : G) = R.exp X) : θ X = Θ g :=
    congrArg Θ (Subtype.ext he.symm)
  have hj : Continuous j := (R.continuous_exp.comp continuous_subtype_val).subtype_mk _
  let U := {X : t | R.IsRegular (R.exp (X : R.lieAlgebra))}
  have ho : IsOpen U := R.isOpen_regularSet.preimage (R.continuous_exp.comp continuous_subtype_val)
  have hct : ContinuousOn θ U := hΘ.1.comp hj.continuousOn (fun _ hx => hx)
  let : MeasurableSpace t := borel t
  let : BorelSpace t := ⟨rfl⟩
  let dx : Measure t := Measure.addHaar
  have hdis := hdist hconn t ht Δ hΔ μ hμ π hirr hu ρ d hmod Θ hΘ θ hθ m hz hdom halt dx inferInstance
  refine descent R ht hΔ hi act sgn ha hθ (fun X hx => ?_)
  refine slice_formula R ht hΔ dx lam act sgn hs h1 hm ?_ U ho θ hct
    (fun f hf hc hfU => hdis f hf hc (fun _ h => hfU h)) hx
  intro s
  refine QuotientGroup.induction_on s fun n => ?_
  have hn := hd.2.1 _ (J.inv_mem n.property)
  refine ⟨(R.adjoint (n : G)⁻¹).toLinearMap.restrict (p := t.toSubmodule) hn, ?_, ?_,
    compactCartanNoncompactDenominator R hconn t ht Δ hΔ n hn⟩
  · intro Y
    refine ⟨⟨R.adjoint (n : G) Y, hd.2.1 _ n.property _ Y.property⟩, Subtype.ext ?_⟩
    change R.adjoint (n : G)⁻¹ (R.adjoint (n : G) (Y : R.lieAlgebra)) = (Y : R.lieAlgebra)
    simp
  · intro ν Y
    rw [(ha n (hd.2.1 n n.property) hn).1]
    rfl

end BlattnerTrace

theorem blattnerCartanTrace
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : BlattnerCartanTraceStatement.{u,v,w} R :=
  BlattnerTrace.assemble R (compactCartanTraceDistribution.{u,v,w} R)

end Langlands.RealReductive
