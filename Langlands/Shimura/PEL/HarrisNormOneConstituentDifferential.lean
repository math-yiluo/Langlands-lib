import Langlands.Shimura.PEL.HarrisNormOneConstituentAction

/-! # The differentiated action on a Harris multiplier-one constituent -/

noncomputable section

open Algebra NumberField
open Langlands.Archimedean Langlands.FiniteVectors
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.KottwitzReal.RealRepresentation.NormOneUnitarySubspace

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}
  {P : RealRepresentation.{u,v,w,h} D C} (V : P.NormOneUnitarySubspace)

local notation "σ" => D.rationalInvolution
local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "M" => I → Matrix (Fin n) (Fin n) ℂ
local notation "B" => ℝ ⊗[ℚ] A
local notation "Kc" => harrisUnitaryCompact n I d
local notation "τ" => harrisArchimedeanInvolution n I d
local notation "S" => {Y : M // τ Y = -Y}
local notation "ι" => KottwitzReal.harrisNormOnePairInclusion D C
local notation "e" => D.harrisNormOneGroupChart C
local notation "b" => D.realMatrixEquiv C
local notation "ν" => ((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real
local instance : Fintype I := Fintype.ofFinite I

/-- The compact-finite subrepresentation of the Hilbert action in the matrix chart. -/
abbrev chartFinitePart :=
  FiniteVectors.subrepresentation (normCompactRepresentation Kc V.chartAction)

/-- The previously restricted finite vectors realize the actual compact-finite subspace
of the chart action. -/
def chartFiniteEquiv {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}
    (hχ : HasCentralCharacter D.rationalInvolution P.linearAction χ) (hP : P.IsUnitaryOnNormOne) :
    ↥((V.finiteSubrepresentation hχ hP).toSubmodule) ≃ₗ[ℂ]
    ↥(V.chartFinitePart.toSubmodule) := by
  refine {
    toFun := fun (x : ↥((V.finiteSubrepresentation hχ hP).toSubmodule)) =>
      ⟨⟨x.val.val, x.property⟩,
        (V.isFiniteVector_chartAction_iff hχ ⟨x.val.val, x.property⟩).mpr x.val.property⟩
    invFun := fun (x : ↥(V.chartFinitePart.toSubmodule)) =>
      ⟨⟨x.val.val, (V.isFiniteVector_chartAction_iff hχ x.val).mp x.property⟩, x.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

variable {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}
  (hχ : HasCentralCharacter D.rationalInvolution P.linearAction χ) (hP : P.IsUnitaryOnNormOne)

theorem chartFiniteEquiv_intertwines (k : Kc) (x : (V.finiteSubrepresentation hχ hP).toSubmodule) :
    V.chartFiniteEquiv hχ hP ((V.finiteSubrepresentation hχ hP).toRepresentation
      ((ι).groupHom k) x) = V.chartFinitePart.toRepresentation k (V.chartFiniteEquiv hχ hP x) := by
  apply Subtype.ext
  apply Subtype.ext
  change P.action ((ι).groupHom k).val x.val.val = (V.chartAction k.val _ : P.Space)
  rw [V.chartAction_coe]
  change P.action ((ι).groupHom k).val x.val.val = P.action ((e).symm k.val).val.val x.val.val
  rw [D.harrisNormOneGroupChart_symm_compact C]

private theorem chartDirection_skew (Y : S) :
    (b).symm (Y : M) + ((σ).baseChange ℝ) ((b).symm (Y : M)) = algebraMap ℝ B 0 := by
  apply (b).injective
  rw [map_add, D.realMatrixEquiv_involution C, AlgEquiv.apply_symm_apply, map_zero, map_zero,
    Y.property, add_neg_cancel]

private def chartDirection (Y : S) : D.realLieAlgebra :=
  ⟨(b).symm (Y : M), 0, chartDirection_skew Y⟩

private theorem chartDirection_multiplier (Y : S) : ν (chartDirection Y) = 0 :=
  ((σ).baseChange ℝ).lieMultiplier_eq D.injective_algebraMap_real _ (chartDirection_skew Y)

private theorem chartDirection_lieHom (Y : S) :
    (ι).lieHom (HarrisUnitaryLieAlgebra.mk (Y : M)) =
      (1 : ℂ) ⊗ₜ[ℝ] chartDirection Y := by
  apply (D.complexLieChartEquiv C).injective
  change (D.complexLieChartEquiv C) ((D.complexLieChartEquiv C).symm
    (harrisUnitaryLieInclusion n I (HarrisUnitaryLieAlgebra.mk (Y : M)))) =
    (D.complexLieChartEquiv C) ((1 : ℂ) ⊗ₜ[ℝ] chartDirection Y)
  rw [LieEquiv.apply_symm_apply, D.complexLieChartEquiv_tmul C, chartDirection_multiplier,
    Complex.ofReal_zero, one_smul]
  change harrisUnitaryLieInclusion n I (HarrisUnitaryLieAlgebra.mk (Y : M)) =
    HarrisLieAlgebra.mk 0 ((b) ((b).symm (Y : M)))
  rw [AlgEquiv.apply_symm_apply]
  rfl

private theorem chartDirection_pointsExp_multiplier (Y : S) (t : ℝ) :
    multiplier σ (D.pointsExp C (t • chartDirection Y)) = 1 := by
  apply Units.ext
  change Real.exp (ν (t • chartDirection Y)) = 1
  rw [map_smul, chartDirection_multiplier, smul_zero, Real.exp_zero]

/-- The unitary exponential curve of a skew direction, obtained from the exponential in
the real similitude group by taking the multiplier-one chart. -/
def chartExp (Y : S) (t : ℝ) : HarrisUnitaryGroup n I d :=
  (e) ⟨⟨D.pointsExp C (t • chartDirection Y), by
    change (multiplier σ (D.pointsExp C (t • chartDirection Y))) ^ 2 = 1
    rw [chartDirection_pointsExp_multiplier, one_pow]⟩,
    chartDirection_pointsExp_multiplier Y t⟩

private theorem chartDirection_exp (Y : S) (t : ℝ) :
    ((e).symm (chartExp Y t)).val.val = D.pointsExp C (t • chartDirection Y) := by
  rw [chartExp, (e).symm_apply_apply]

theorem chartExp_matrix (Y : S) (t : ℝ) :
    ((chartExp Y t).val : M) = NormedSpace.exp (t • (Y : M)) := by
  have he := D.harrisNormOneGroupChart_symm_val C (chartExp Y t)
  rw [chartDirection_exp] at he
  have he' := congrArg (C.realSimilitudesEquiv D.totallyRealBasis) he
  rw [MulEquiv.apply_symm_apply] at he'
  have hm := congrArg (fun g => (g.val.1 : M)) he'
  change (b) ((D.pointsExp C (t • chartDirection Y)).val.1 : B) =
    ((chartExp Y t).val : M) at hm
  rw [← hm, D.pointsExp_coe, D.realMatrixEquiv_realExp]
  change NormedSpace.exp ((b) (t • (b).symm (Y : M))) = _
  rw [map_smul, AlgEquiv.apply_symm_apply]

/-- The Lie action used in multiplier-one cohomology differentiates the chart action
along the real matrix exponential in every tangent direction. -/
theorem chartAction_hasDerivAt (Y : S) (x : (V.finiteSubrepresentation hχ hP).toSubmodule) :
    HasDerivAt
      (fun t : ℝ => V.chartAction (chartExp Y t)
        (V.chartFiniteEquiv hχ hP x : V.carrier))
      (V.chartFiniteEquiv hχ hP (V.finiteLie hχ hP ((ι).lieHom
        (HarrisUnitaryLieAlgebra.mk (Y : M))) x) : V.carrier) 0 := by
  let T := V.carrier.orthogonalProjectionOnto.restrictScalars ℝ
  have hd := T.hasFDerivAt.comp_hasDerivAt 0 (P.differentiates (chartDirection Y) x.val)
  convert hd using 1
  · funext t
    rw [Function.comp_apply, ← chartDirection_exp Y t]
    change V.chartAction (chartExp Y t) (V.chartFiniteEquiv hχ hP x : V.carrier) =
      T ((V.chartAction (chartExp Y t)
        (V.chartFiniteEquiv hχ hP x : V.carrier) : V.carrier) : P.Space)
    exact (V.carrier.orthogonalProjectionOnto_mem_subspace_eq_self _).symm
  · rw [chartDirection_lieHom]
    change (V.chartFiniteEquiv hχ hP (V.finiteLie hχ hP
      ((1 : ℂ) ⊗ₜ[ℝ] chartDirection Y) x) : V.carrier) =
      T ((V.chartFiniteEquiv hχ hP (V.finiteLie hχ hP
        ((1 : ℂ) ⊗ₜ[ℝ] chartDirection Y) x) : V.carrier) : P.Space)
    exact (V.carrier.orthogonalProjectionOnto_mem_subspace_eq_self _).symm

end Langlands.Shimura.KottwitzReal.RealRepresentation.NormOneUnitarySubspace
