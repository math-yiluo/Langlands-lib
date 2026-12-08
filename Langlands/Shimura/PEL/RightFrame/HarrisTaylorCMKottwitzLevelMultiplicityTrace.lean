import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzLevelMultiplicity
import Langlands.Analysis.OperatorTraceFiniteCompression
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # The multiplicity trace at a finite level -/

noncomputable section


set_option autoImplicit false

open MeasureTheory Set
open scoped CompactlySupported Topology
open Langlands.Analysis Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Analysis.NormalizedAverage
open Langlands.TraceFormula.IsotypicTrace Langlands.TraceFormula.L2Factorization

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "G₁" => normOne σ
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints σ
local notation "H" => QuotientPoints σ
local notation "Λ" => rationalSubgroup σ
local notation "Q" => LeftQuotient Λ

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable (μH : Measure (QuotientPoints σ)) (ν : Measure (LeftQuotient (rationalSubgroup σ)))
  (hν : IsCompatible (rationalSubgroup σ) μH Measure.count ν)

local notation "V" => Lp ℂ 2 ν
local notation "π" => quotientRightRegular Λ ν hν.right_invariant
local notation "α" => quotientRealAction σ μH ν hν

variable [T2Space (QuotientPoints σ)] [LocallyCompactSpace (QuotientPoints σ)]
  [SecondCountableTopology (QuotientPoints σ)] [DiscreteTopology (rationalSubgroup σ)]
  [μH.IsHaarMeasure] [CompactSpace (LeftQuotient (rationalSubgroup σ))]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints σ)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints σ)]

open Langlands.Analysis.OperatorIdeals

/-- Compress a bounded operator on the quotient to the level-fixed
subspace of a real multiplicity space. -/
def levelFixedMultiplicityCompression (J : Subgroup Gf)
    (E W : Submodule ℂ V) [CompleteSpace W] (hEc : IsClosed (E : Set V))
    (hW : ∀ (a : G₁), ∀ x ∈ W, α a x ∈ W)
    (hWirr : ∀ U : Submodule ℂ V, U ≤ W → IsClosed (U : Set V) →
      (∀ a, ∀ x ∈ U, α a x ∈ U) → U = ⊥ ∨ U = W)
    (w₀ : W) (hw₀ : ‖w₀‖ = 1) (Y : V →L[ℂ] V) :
    let N := levelFixedMultiplicitySpace σ μH ν hν J E W hW hWirr w₀ hw₀
    N →L[ℂ] N := by
  intro N
  have hN : IsClosed (N : Set V) :=
    (isClosed_multiplicitySpace α E W hW (inner_quotientRealAction σ μH ν hν) hWirr w₀ hw₀
      hEc).inter (isClosed_quotientLevelFixed σ μH ν hν J)
  let : CompleteSpace N := hN.completeSpace_coe
  exact N.orthogonalProjectionOnto ∘L Y ∘L N.subtypeL

set_option maxHeartbeats 600000 in
/-- The scale-corrected finite Hecke operator on the full real multiplicity
space has the ordinary linear trace of its restriction to the level-fixed
multiplicity space. -/
theorem multiplicityTrace_eq_trace_levelFixed
    {χ : Subgroup.center (σ.Points ℝ) →* ℂˣ} (J : OpenSubgroup Gf)
    (hJ : IsCompact (J : Set Gf)) {R : Type*} [CommRing R]
    (emb : R →+* ℂ) (w : LevelHecke.LevelHeckeAlgebra R J.toSubgroup)
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (μf : Measure Gf) [μf.IsHaarMeasure]
    (hvol : μf (J : Set Gf) = 1)
    (hμ : Measure.map (orbitProductCoordinates σ) (μ₁.prod μf) = μH)
    (E W : Submodule ℂ V) [CompleteSpace W] (hEc : IsClosed (E : Set V))
    (hEf : ∀ (k : Gf), ∀ x ∈ E, π ((1, k) : H) x ∈ E)
    (hW : ∀ (a : G₁), ∀ x ∈ W, α a x ∈ W)
    (hWirr : ∀ U : Submodule ℂ V, U ≤ W → IsClosed (U : Set V) →
      (∀ a, ∀ x ∈ U, α a x ∈ U) → U = ⊥ ∨ U = W)
    (w₀ : W) (hw₀ : ‖w₀‖ = 1) (Y : V →L[ℂ] V)
    (hY : ∀ x, Y x = ∫ g, compactFiniteTest σ χ J.toSubgroup emb J.isOpen hJ w.1 g •
      π ((1, g) : H) x ∂μf) :
    let M := multiplicitySpace α E W hW (inner_quotientRealAction σ μH ν hν) hWirr w₀ hw₀
    letI : CompleteSpace M := (isClosed_multiplicitySpace α E W hW
      (inner_quotientRealAction σ μH ν hν) hWirr w₀ hw₀ hEc).completeSpace_coe
    let N := levelFixedMultiplicitySpace σ μH ν hν J.toSubgroup E W hW hWirr w₀ hw₀
    let B := levelFixedMultiplicityCompression σ μH ν hν J.toSubgroup E W hEc hW hWirr w₀ hw₀ Y
    (∀ x : N, (B x : V) = Y x) ∧
      operatorTrace (M.orthogonalProjectionOnto ∘L Y ∘L M.subtypeL) =
        LinearMap.trace ℂ N B.toLinearMap := by
  intro M N B
  let hinner := inner_quotientRealAction σ μH ν hν
  let S := quotientLevelFixed σ μH ν hν J.toSubgroup
  have hSc : IsClosed (S : Set V) := isClosed_quotientLevelFixed σ μH ν hν J.toSubgroup
  let : CompleteSpace E := hEc.completeSpace_coe
  let : CompleteSpace M := (isClosed_multiplicitySpace α E W hW
    hinner hWirr w₀ hw₀ hEc).completeSpace_coe
  let : FiniteDimensional ℂ N := by
    change FiniteDimensional ℂ ↥(levelFixedMultiplicitySpace σ μH ν hν J.toSubgroup E W hW
      hWirr w₀ hw₀)
    rw [← multiplicitySpace_inf_levelFixed σ μH ν hν J.toSubgroup E W hEc hW hWirr w₀ hw₀]
    exact finiteDimensional_levelFixedMultiplicitySpace σ μH ν hν J hJ μ₁ μf hvol hμ
      (E ⊓ S) W (hEc.inter hSc) inf_le_right hW hWirr w₀ hw₀
  let : T2Space Q := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  let β := (π).comp (MonoidHom.inr G₁ Gf)
  let b := compactFiniteTest σ χ J.toSubgroup emb J.isOpen hJ w.1
  have hY' (x : V) : Y x = ∫ g : Gf, b g • β g x ∂μf := hY x
  have hcont (x : V) : Continuous (fun g : Gf => β g x) :=
    (continuous_quotientRightRegular_apply Λ ν hν.right_invariant x).comp
      (continuous_const.prodMk continuous_id)
  have hint (x : V) : Integrable (fun g : Gf => b g • β g x) μf :=
    (b.continuous.smul (hcont x)).integrable_of_hasCompactSupport b.hasCompactSupport.smul_right
  have hYcomm (a : G₁) : Commute Y (α a) := by
    apply ContinuousLinearMap.ext
    intro x
    change Y (α a x) = α a (Y x)
    rw [hY', hY', ← (α a).integral_comp_comm (hint x)]
    apply integral_congr_ae
    filter_upwards with g
    rw [map_smul]
    exact congrArg (b g • ·) (quotientRightRegular_real_finite_comm σ μH ν hν a g x)
  have hYE : ∀ x ∈ E, Y x ∈ E := by
    intro x hx
    rw [hY']
    exact integral_mem_of_isClosed E hEc (hint x) (fun g => E.smul_mem _ (hEf g x hx))
  have hYS (x : V) : Y x ∈ S := by
    intro k hk
    have hb (g : Gf) : b (k * g) = b g := by
      have hw := congrArg (fun u : Gf ⧸ J.toSubgroup →₀ R => u g)
        (w.2 ⟨k⁻¹, J.inv_mem hk⟩)
      change (Langlands.Induction.permutation R Gf (Gf ⧸ J.toSubgroup) R k⁻¹ w.1) g = w.1 g at hw
      rw [Langlands.Induction.permutation_apply, inv_inv, MulAction.Quotient.smul_mk,
        smul_eq_mul] at hw
      simp only [b, compactFiniteTest_apply, map_mul,
        finiteScaleCharacter_eq_one_of_mem_compact σ χ J.toSubgroup hJ hk, one_mul, hw]
    change β k (Y x) = Y x
    rw [hY', ← (β k).integral_comp_comm (hint x)]
    calc
      _ = ∫ g : Gf, b (k * g) • β (k * g) x ∂μf := by
        apply integral_congr_ae
        filter_upwards with g
        rw [hb, map_smul, map_mul, mul_apply_eq_comp]
      _ = _ := integral_mul_left_eq_self (fun g : Gf => b g • β g x) k
  have hYN (x : M) : Y x ∈ N :=
    ⟨mapsTo_multiplicitySpace α E W hW hinner hWirr w₀ hw₀ hYcomm hYE x x.2, hYS x⟩
  let A : M →L[ℂ] N := (Y ∘L M.subtypeL).codRestrict N hYN
  let i : N →L[ℂ] M := N.subtypeL.codRestrict M (fun x => x.2.1)
  have hN : IsClosed (N : Set V) :=
    (isClosed_multiplicitySpace α E W hW hinner hWirr w₀ hw₀ hEc).inter hSc
  let : CompleteSpace N := hN.completeSpace_coe
  have hB (x : N) : (B x : V) = Y x := by
    change N.starProjection (Y x) = Y x
    exact N.starProjection_eq_self_iff.mpr (hYN (i x))
  refine ⟨hB, ?_⟩
  have hB' : B = A ∘L i := by
    apply ContinuousLinearMap.ext
    intro x
    exact Subtype.ext (hB x)
  have hcompression : M.orthogonalProjectionOnto ∘L Y ∘L M.subtypeL = i ∘L A := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change (M.orthogonalProjectionOnto (Y x) : V) = Y x
    exact M.starProjection_eq_self_iff.mpr (hYN x).1
  rw [hB', hcompression, (operatorTrace_finite_compression i A).2]
  let basis := stdOrthonormalBasis ℂ N
  rw [operatorTrace_eq_sum_diagonal basis, LinearMap.trace_eq_sum_inner _ basis]
  rfl

end Langlands.Shimura.KottwitzGlobal
