import Langlands.Analysis.OperatorTraceOrthogonalCompression
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCompactTest
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzQuotientExpansion

/-! # The compact quotient trace on finite level fixed vectors -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

open MeasureTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal LevelHecke

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] (σ : AlgebraInvolution ℚ A)

local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints σ
local notation "H" => QuotientPoints σ
local notation "Λ" => rationalSubgroup σ
local notation "Q" => LeftQuotient (rationalSubgroup σ)

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable (μH : Measure (QuotientPoints σ)) (ν : Measure (LeftQuotient (rationalSubgroup σ)))
  (hν : IsCompatible (rationalSubgroup σ) μH Measure.count ν)

local notation "π" => quotientRightRegular Λ ν hν.right_invariant
local notation "V" => Lp ℂ 2 ν

/-- Fixed vectors of the finite level in the quotient Hilbert space. -/
def quotientLevelFixed (J : Subgroup Gf) : Submodule ℂ V where
  carrier := {x | ∀ k ∈ J, π ((1, k) : H) x = x}
  zero_mem' := fun k _ => map_zero (π ((1, k) : H))
  add_mem' := by
    intro x y hx hy g hg
    rw [map_add, hx g hg, hy g hg]
  smul_mem' := by
    intro c x hx g hg
    rw [map_smul, hx g hg]

theorem isClosed_quotientLevelFixed (J : Subgroup Gf) :
    IsClosed (quotientLevelFixed σ μH ν hν J : Set V) := by
  have he : (quotientLevelFixed σ μH ν hν J : Set V) =
      ⋂ g : J, {x | π ((1, g.val) : H) x = x} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
    rfl
  rw [he]
  exact isClosed_iInter fun g : J => isClosed_eq (π ((1, g.val) : H)).continuous continuous_id

variable {R : Type*} [CommRing R] (emb : R →+* ℂ)
  (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints σ))
  (hJ : IsCompact (J.toSubgroup : Set (AlgebraInvolution.FiniteAdelicPoints σ)))

theorem compactQuotientTest_left_levelInvariant {χ : Subgroup.center (σ.Points ℝ) →* ℂˣ}
    (fInf : TestFunction σ χ) (w : LevelHeckeAlgebra R J.toSubgroup)
    {k : Gf} (hk : k ∈ J) (y : H) :
    let z : H := (1, k)
    compactQuotientTest σ χ J.toSubgroup emb J.isOpen hJ fInf w.1 (z * y) =
      compactQuotientTest σ χ J.toSubgroup emb J.isOpen hJ fInf w.1 y := by
  intro z
  have hfixed := w.2 (⟨k⁻¹, J.inv_mem hk⟩ : J.toSubgroup)
  have hw := congrArg (fun u : Gf ⧸ J.toSubgroup →₀ R => u (y.2 : Gf ⧸ J.toSubgroup)) hfixed
  change (Langlands.Induction.permutation R Gf (Gf ⧸ J.toSubgroup) R k⁻¹ w.1)
    (y.2 : Gf ⧸ J.toSubgroup) = w.1 (y.2 : Gf ⧸ J.toSubgroup) at hw
  rw [Langlands.Induction.permutation_apply, inv_inv, MulAction.Quotient.smul_mk,
    smul_eq_mul] at hw
  let ky : H := (y.1, k * y.2)
  have hprod : z * y = ky := Prod.ext (one_mul _) rfl
  rw [hprod, compactQuotientTest_apply σ χ J.toSubgroup emb J.isOpen hJ fInf w.1 ky,
    compactQuotientTest_apply σ χ J.toSubgroup emb J.isOpen hJ fInf w.1 y]
  change fInf.toFun y.1.val * ((finiteScaleCharacter σ χ (k * y.2) : ℂ) *
    emb (w.1 (k * y.2 : Gf))) = _
  rw [map_mul, finiteScaleCharacter_eq_one_of_mem_compact σ χ J.toSubgroup hJ hk, one_mul, hw]

variable [T2Space (QuotientPoints σ)] [LocallyCompactSpace (QuotientPoints σ)]
  [SecondCountableTopology (QuotientPoints σ)] [DiscreteTopology (rationalSubgroup σ)]
  [μH.IsHaarMeasure]

theorem quotientIntegratedAction_mem_levelFixed {χ : Subgroup.center (σ.Points ℝ) →* ℂˣ}
    (fInf : TestFunction σ χ) (w : LevelHeckeAlgebra R J.toSubgroup) (x : V) :
    quotientIntegratedAction σ μH ν hν
        (compactQuotientTest σ χ J.toSubgroup emb J.isOpen hJ fInf w.1) x ∈
      quotientLevelFixed σ μH ν hν J.toSubgroup := by
  let : T2Space Q := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  let F := compactQuotientTest σ χ J.toSubgroup emb J.isOpen hJ fInf w.1
  have hI : Integrable (fun g : H => F g • π g x) μH :=
    isometricActionIntegrand_integrable μH π
      (norm_quotientRightRegular_apply Λ ν hν.right_invariant)
      (aestronglyMeasurable_quotientRightRegular_apply Λ ν hν.right_invariant μH)
      F (F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport) x
  intro k hk
  let z : H := (1, k)
  change π z (∫ g, F g • π g x ∂μH) = ∫ g, F g • π g x ∂μH
  rw [← (π z).integral_comp_comm hI]
  calc
    _ = ∫ g, F (z * g) • π (z * g) x ∂μH := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      have hF := compactQuotientTest_left_levelInvariant σ emb J hJ fInf w hk g
      change F (z * g) = F g at hF
      rw [hF, map_smul, map_mul, mul_apply_eq_comp]
    _ = _ := integral_mul_left_eq_self (fun g : H => F g • π g x) z

/-- The trace on the closed subspace of vectors fixed by the finite level. -/
def quotientLevelTrace (J₀ : Subgroup Gf) (B : V →L[ℂ] V) : ℂ :=
  let S := quotientLevelFixed σ μH ν hν J₀
  let : CompleteSpace S := (isClosed_quotientLevelFixed σ μH ν hν J₀).completeSpace_coe
  operatorTrace (orthogonalCompression S B)

/-- A trace-class compact test of a finite Hecke element has the same trace on
the quotient Hilbert space and on its level-fixed part. -/
theorem operatorTrace_quotientIntegratedAction_eq_levelTrace
    {χ : Subgroup.center (σ.Points ℝ) →* ℂˣ}
    (fInf : TestFunction σ χ) (w : LevelHeckeAlgebra R J.toSubgroup) :
    let B := quotientIntegratedAction σ μH ν hν
      (compactQuotientTest σ χ J.toSubgroup emb J.isOpen hJ fInf w.1)
    IsTraceClass B → operatorTrace B = quotientLevelTrace σ μH ν hν J.toSubgroup B := by
  intro B hB
  let S := quotientLevelFixed σ μH ν hν J.toSubgroup
  let : CompleteSpace S := (isClosed_quotientLevelFixed σ μH ν hν J.toSubgroup).completeSpace_coe
  have hzero : orthogonalCompression Sᗮ B = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change Sᗮ.orthogonalProjectionOnto (B x.val) = 0
    apply Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
    exact S.le_orthogonal_orthogonal (quotientIntegratedAction_mem_levelFixed σ μH ν hν
      emb J hJ fInf w x.val)
  rw [(operatorTrace_orthogonalCompression_add S B hB).2.2, hzero, operatorTrace_zero, add_zero]
  rfl

end Langlands.Shimura.KottwitzGlobal
