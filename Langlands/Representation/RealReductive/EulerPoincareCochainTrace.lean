import Langlands.Analysis.OperatorTraceProof
import Langlands.Analysis.TraceClassIdealProof
import Langlands.LinearAlgebra.ExteriorPowerAlternatingTraceProof
import Langlands.Representation.RealReductive.EulerPoincareCochainComparison
import Langlands.Representation.RealReductive.EulerPoincareCompactTrace
import Langlands.Representation.RealReductive.FiniteDimensionalTensorCharacter
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.TraceFormula.RestrictedTensor.LocalTrace

/-!
# The compact integral and the alternating cochain trace

Compact averaging computes the trace of each cochain endomorphism. The trace on
the source of its compact intertwiners is a product of an exterior trace and the
finite coefficient trace. The alternating sum of the exterior traces gives the
determinant in the Lefschetz density.
-/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

local notation "K" => R.maximalCompact
local notation "L" => R.complexLieAlgebra
local notation "P" => R.harishChandraPair
local notation "𝔨" => R.harishChandraPair.kAlgebra.toSubmodule
local notation "Q" => R.complexLieAlgebra ⧸ R.harishChandraPair.kAlgebra.toSubmodule

set_option maxHeartbeats 600000 in
private theorem det_eq_alternatingTangentTrace (D : Module.End ℂ L) (hD : 𝔨 ≤ (𝔨).comap D)
    (k : K) :
    LinearMap.det (1 - R.complexPProjection ∘ₗ
      (R.complexAdjoint (k : G)⁻¹).toLinearEquiv.toLinearMap ∘ₗ D ∘ₗ R.complexPInclusion) =
    ∑ q ∈ Finset.range (Module.finrank ℂ L + 1), (-1 : ℂ) ^ q *
      LinearMap.trace ℂ (⋀[ℂ]^q Q)
        (exteriorPower.map q ((P).tangentAction k⁻¹ ∘ₗ (𝔨).mapQ 𝔨 D hD)) := by
  let e := R.tangentQuotientEquivComplexP
  let U := (P).tangentAction k⁻¹ ∘ₗ (𝔨).mapQ 𝔨 D hD
  have he : e.conj U = _ := R.tangentQuotientEquivComplexP_conj k D hD
  have hdet : LinearMap.det (1 - e.conj U) = LinearMap.det (1 - U) := by
    rw [← show e.conj (1 - U) = 1 - e.conj U by rw [map_sub]; exact congrArg (· - e.conj U) e.conj_id]
    exact LinearMap.det_conj (1 - U) e
  rw [← he, hdet]
  rw [Langlands.LinearAlgebra.exteriorPowerAlternatingTrace ℂ Q U]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (𝔨).finrank_quotient_le))
  intro q _ hq
  have hq' : Module.finrank ℂ Q < q := by
    rw [Finset.mem_range, not_lt] at hq
    omega
  let := subsingleton_tangentExteriorPower R q hq'
  rw [Subsingleton.elim (exteriorPower.map q U) 0, map_zero, mul_zero]

variable (F : HilbertRepresentation.{v, w₂} G) [FiniteDimensional ℂ F.Space]

local notation "HF" => harishChandraSpace R F.toFrechet

private theorem trace_dual_comp (τ : Representation ℂ K HF)
    (hτ : ∀ k x, (τ k x).val = F.action (k : G) x.val)
    (θF : F.Space →L[ℂ] F.Space) (A : Module.End ℂ HF)
    (hA : ∀ x, (A x).val = θF x.val) (k : K) :
    LinearMap.trace ℂ (Module.Dual ℂ HF) (τ.dual k⁻¹ ∘ₗ Module.Dual.transpose A) =
      LinearMap.trace ℂ F.Space (θF ∘L F.action (k : G)).toLinearMap := by
  let e : HF ≃ₗ[ℂ] F.Space :=
    LinearEquiv.ofBijective (HF).subtype ⟨Subtype.val_injective, fun y => ⟨⟨y, by
      rw [R.harishChandraSpace_eq_top_of_finiteDimensional F]
      exact Submodule.mem_top⟩, rfl⟩⟩
  have : FiniteDimensional ℂ HF := Module.Finite.equiv e.symm
  have he (x : HF) : e x = x.val := rfl
  have h : e.conj (A ∘ₗ τ k) = (θF ∘L F.action (k : G)).toLinearMap := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    change e (A (τ k y)) = θF (F.action (k : G) (e y))
    rw [he, hA, hτ, he]
  rw [Representation.dual_apply, inv_inv, ← Module.Dual.transpose_comp,
    LinearMap.trace_transpose', ← LinearMap.trace_conj' (A ∘ₗ τ k) e, h]

variable (V : HilbertRepresentation.{v, w} G)

local notation "HV" => harishChandraSpace R V.toFrechet

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- The Lefschetz integral is trace class and has the alternating trace of the finite
relative cochain spaces, for cochain maps given by transport of the coefficients and arguments. -/
theorem lefschetzTrace_eq_cochainTrace
    (hadm : IsAdmissibleLC V.action K)
    {ρ : Representation ℂ K HV} {dρ : L →ₗ⁅ℂ⁆ Module.End ℂ HV}
    {τ : Representation ℂ K HF} {dτ : L →ₗ⁅ℂ⁆ Module.End ℂ HF}
    (hV : IsHarishChandraModuleOf R V.toFrechet ρ dρ)
    (hF : IsHarishChandraModuleOf R F.toFrechet τ dτ)
    (D : Module.End ℂ L) (hD : 𝔨 ≤ (𝔨).comap D)
    (I : V.Space →L[ℂ] V.Space) (I₀ : Module.End ℂ HV)
    (hI : ∀ x, (I₀ x).val = I x.val)
    (θF : F.Space →L[ℂ] F.Space) (A : Module.End ℂ HF) (hA : ∀ x, (A x).val = θF x.val)
    (T : ∀ q, Module.End ℂ ((P).cochains (ρ.tprod τ) (lieTensorRepresentation dρ dτ) q))
    (hT : ∀ q c x, (T q c).val x = TensorProduct.map I₀ A (c.val (fun i => D (x i)))) :
    (∀ q, Module.Finite ℂ ((P).cochains (ρ.tprod τ) (lieTensorRepresentation dρ dτ) q)) ∧
      HasTwistedTraceOn V.action K R.maximalCompactHaar (R.lefschetzDensity F θF D) I
        (∑ q ∈ Finset.range (Module.finrank ℂ L + 1), (-1 : ℂ) ^ q * LinearMap.trace ℂ _ (T q)) := by
  classical
  let : FiniteDimensional ℂ F.toFrechet.Space := inferInstanceAs (FiniteDimensional ℂ F.Space)
  let : FiniteDimensional ℂ HF := inferInstance
  let N := Finset.range (Module.finrank ℂ L + 1)
  let X (q : ℕ) := (⋀[ℂ]^q Q) ⊗[ℂ] Module.Dual ℂ HF
  let α (q : ℕ) : Representation ℂ K (X q) := ((P).tangentExteriorAction q).tprod τ.dual
  let S (q : ℕ) : Module.End ℂ (X q) :=
    TensorProduct.map (exteriorPower.map q ((𝔨).mapQ 𝔨 D hD)) (Module.Dual.transpose A)
  let weight (q : ℕ) (k : K) := LinearMap.trace ℂ (X q) (α q k⁻¹ ∘ₗ S q)
  let hP := R.harishChandraPair_isCompatible
  let hderiv := (isGKModule_tensor hP hV.2.2 hF.2.2).2.2.1
  let e (q : ℕ) := (P).tensorCochainsEquivTangentIntertwiners ρ τ
    (lieTensorRepresentation dρ dτ) hP hderiv q
  have hCompact (q : ℕ) :
      Module.Finite ℂ ((P).cochains (ρ.tprod τ) (lieTensorRepresentation dρ dτ) q) ∧
      ∃ U : V.Space →L[ℂ] V.Space, IsTraceClass U ∧ operatorTrace U = LinearMap.trace ℂ _ (T q) ∧
        ∀ x : V.Space, Integrable (fun k : K => weight q k • V.action (k : G) (I x))
          R.maximalCompactHaar ∧ U x = ∫ k : K, weight q k • V.action (k : G) (I x)
          ∂R.maximalCompactHaar := by
    have hα (x : X q) (l : Module.Dual ℂ (X q)) : Continuous fun k => l (α q k x) :=
      continuous_tangentExteriorDual_coefficient R τ hF.2.2.2.1 q x l
    have hConj (f : (α q).IntertwiningMap ρ) (x : X q) :
        ((e q).conj (T q) f x).val = I (f (S q x)).val := by
      rw [← hI]
      exact congrArg Subtype.val
        ((P).tensorCochainsEquivTangentIntertwiners_conj_apply ρ τ _ hP hderiv
          q D hD I₀ A (T q) (hT q) f x)
    obtain ⟨hFin, U, hU, htr, hInt⟩ :=
      compactTrace_harishChandraIntertwiners R V (X := X q) hadm ρ hV.1 (α q) hα I (S q)
        ((e q).conj (T q)) hConj
    let c := (P).cochains (ρ.tprod τ) (lieTensorRepresentation dρ dτ) q
    let : AddCommGroup c := @Submodule.addCommGroup ℂ (L [⋀^Fin q]→ₗ[ℂ] (HV ⊗[ℂ] HF))
      _ AlternatingMap.instAddCommGroup _ c
    have hTraceConj := LinearMap.trace_conj' (M := c) (N := (α q).IntertwiningMap ρ) (T q) (e q)
    exact ⟨Module.Finite.equiv (e q).symm, U, hU, htr.trans hTraceConj, hInt⟩
  refine ⟨fun q => (hCompact q).1, ?_⟩
  choose U hU htr hInt using fun q => (hCompact q).2
  have hDensity (k : K) : R.lefschetzDensity F θF D (k : G) =
      ∑ q ∈ N, (-1 : ℂ) ^ q * weight q k := by
    unfold RealReductiveGroup.lefschetzDensity
    rw [det_eq_alternatingTangentTrace R D hD k, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    have h : weight q k = LinearMap.trace ℂ (⋀[ℂ]^q Q)
        (exteriorPower.map q ((P).tangentAction k⁻¹ ∘ₗ (𝔨).mapQ 𝔨 D hD)) *
        LinearMap.trace ℂ F.Space (θF ∘L F.action (k : G)).toLinearMap := by
      let a := (P).tangentExteriorAction q k⁻¹
      let b := exteriorPower.map q ((𝔨).mapQ 𝔨 D hD)
      have hab : a ∘ₗ b = exteriorPower.map q ((P).tangentAction k⁻¹ ∘ₗ (𝔨).mapQ 𝔨 D hD) :=
        (exteriorPower.map_comp (n := q) _ _).symm
      have he := TensorProduct.map_comp a (τ.dual k⁻¹) b (Module.Dual.transpose A)
      calc
        weight q k = LinearMap.trace ℂ (X q)
            (TensorProduct.map (a ∘ₗ b) (τ.dual k⁻¹ ∘ₗ Module.Dual.transpose A)) :=
          congrArg (LinearMap.trace ℂ (X q)) he.symm
        _ = _ := by
          rw [LinearMap.trace_tensorProduct', hab, trace_dual_comp R F τ hF.1 θF A hA k]
    rw [h]
    ac_rfl
  obtain ⟨hclass, htrace⟩ := Langlands.TraceFormula.RestrictedTensor.isTraceClass_sum_and_trace N
    (fun q => (-1 : ℂ) ^ q • U q) (fun q _ => isTraceClass_smul _ _ (hU q))
  rw [show (∑ q ∈ N, operatorTrace ((-1 : ℂ) ^ q • U q)) =
      ∑ q ∈ N, (-1 : ℂ) ^ q * LinearMap.trace ℂ _ (T q) by
    apply Finset.sum_congr rfl
    intro q _
    rw [operatorTrace_smul _ _ (hU q), htr q]] at htrace
  refine ⟨∑ q ∈ N, (-1 : ℂ) ^ q • U q, hclass, htrace, fun x => ?_⟩
  have hfun (k : K) : R.lefschetzDensity F θF D (k : G) • V.action (k : G) (I x) =
      ∑ q ∈ N, (-1 : ℂ) ^ q • (weight q k • V.action (k : G) (I x)) := by
    simp only [hDensity, Finset.sum_smul, mul_smul]
  have hfun' : (fun k : K => R.lefschetzDensity F θF D (k : G) • V.action (k : G) (I x)) =
      fun k : K => ∑ q ∈ N, (-1 : ℂ) ^ q • (weight q k • V.action (k : G) (I x)) := funext hfun
  let f (q : ℕ) (k : K) := weight q k • V.action (k : G) (I x)
  have hi (q : ℕ) (_ : q ∈ N) : Integrable (fun k : K => (-1 : ℂ) ^ q • f q k)
      R.maximalCompactHaar := ((hInt q x).1).smul ((-1 : ℂ) ^ q)
  rw [hfun']
  refine ⟨integrable_finsetSum N hi, ?_⟩
  calc
    (∑ q ∈ N, (-1 : ℂ) ^ q • U q) x =
        ∑ q ∈ N, ∫ k : K, (-1 : ℂ) ^ q • f q k ∂R.maximalCompactHaar := by
      rw [sum_apply]
      apply Finset.sum_congr rfl
      intro q _
      rw [smul_apply, integral_smul]
      exact congrArg ((-1 : ℂ) ^ q • ·) (hInt q x).2
    _ = _ := (integral_finsetSum N hi).symm

end Langlands.RealReductive
