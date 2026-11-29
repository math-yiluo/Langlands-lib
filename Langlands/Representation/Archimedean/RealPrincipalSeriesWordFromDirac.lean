import Langlands.Analysis.PolynomialFiltrationWordBound
import Langlands.Representation.Archimedean.RealPrincipalSeriesDegreeBound
import Langlands.Representation.Archimedean.RealStandardProfileApproximation
import Langlands.Representation.Archimedean.SmoothCasselmanWallachPrincipalSeries

/-! # The principal-series word bound from the compact Dirac estimate -/

noncomputable section

open Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open DerivativeSmoothVectors OrthogonalFinitePolynomial SmoothCasselmanWallachBound
open Langlands.Global.RankinSelbergGlobal
open Langlands.Analysis.PolynomialFiltrationWordBound

attribute [local instance 100] LieRing.ofAssociativeRing

universe uE

local notation "G" n:max => Langlands.GeneralLinear n ℝ
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "M" n:max => Matrix (Fin n) (Fin n) ℝ
local notation "V" n:max ds:max => kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)

/-- The compact Dirac estimate gives the word-seminorm bound for all compact-finite scalar
real principal series mapped into genuine Banach smooth vectors. -/
def RealPrincipalSeriesWordFromDiracStatement : Prop :=
  RealStandardCompactDirac.RealStandardCompactDiracStatement →
    RealPrincipalSeriesWordBoundStatement.{uE}

set_option maxHeartbeats 1200000 in
theorem realPrincipalSeriesWordBound_of_compactDirac : RealPrincipalSeriesWordFromDiracStatement.{uE} := by
  intro hDirac r cs hcs E _ _ _ R f hR hf
  classical
  let n := r + 1
  let ds := cs.map RealBlock.character
  let U := V n ds
  let P := compactFiniteProfile (n := n) ds
  let : NormedAddCommGroup U := NormedAddCommGroup.induced U C(O n, ℂ) P (injective_compactFiniteProfile ds)
  let : NormedSpace ℂ U := NormedSpace.induced ℂ U C(O n, ℂ) P
  let T : U →ₗ[ℂ] E := (derivativeCLM (matrixModel ℝ n) R []).toLinearMap.comp f
  let D := realStandardDirection (n := n) ds
  have hn : 0 < n := Nat.succ_pos r
  obtain ⟨C, d, hC, hDegree⟩ := realPrincipalSeriesDegreeBound hDirac r cs hcs E R f hR hf
  obtain ⟨Γ, B, hB, hApprox⟩ := realStandardProfileApproximation n hn
  let W (N : ℕ) : Submodule ℂ U := (continuousDegree n N).comap P
  have hMono : Monotone W := fun i j hij v hv =>
    mem_continuousDegree.mpr (RealKTypeCount.degreeLE_mono hij (mem_continuousDegree.mp hv))
  have hCover (v : U) : ∃ N, v ∈ W N := by
    obtain ⟨N, hN⟩ := RealKTypeCount.exists_mem_layer_degreeLE (realStandardModule_le_principalSeries n ds) v
    exact ⟨N, mem_continuousDegree.mpr hN⟩
  obtain ⟨S, F, hF, hBound⟩ := polynomialFiltrationWordBound U E W T (M n) Γ D C B d
    hC hB hMono hCover hDegree (hApprox ds)
  let I := matrixModel ℝ n
  let R₀ := RealStandardCompactBanach.representation (n := n) ds
  let e := (smoothKFinite ℝ n R₀).subtype.comp (RealStandardCompactBanach.compactFiniteEquiv ds).toLinearMap
  have hEmpty (v : U) : ‖derivativeCLM I R₀ [] (e v)‖ = ‖v‖ := by
    rw [derivativeCLM_apply, iteratedLieDerivative_nil]
    change ‖(toSmooth I R₀ (RealStandardCompactBanach.derivativeEquiv ds ⟨v.val, v.property.1⟩)).val‖ = _
    rw [RealStandardCompactBanach.toSmooth_derivativeEquiv]
    rfl
  have hWord (Xs : List (M n)) (v : U) :
      ‖applyWord D Xs v‖ = ‖derivativeCLM I R₀ Xs (e v)‖ := by
    change ‖gkWord (realStandardLie n ds) Xs v‖ = _
    rw [← hEmpty, map_gkWord _ R₀ e (RealStandardCompactBanach.isSmoothGKIntertwiner_compactFiniteEquiv ds).2,
      derivativeCLM_nil_operatorWord]
  refine ⟨S, F, hF, fun v => ?_⟩
  change ‖T v‖ ≤ F * ∑ Xs ∈ S, ‖derivativeCLM I R₀ Xs (e v)‖
  simpa only [hWord] using hBound v

end Langlands.Archimedean
