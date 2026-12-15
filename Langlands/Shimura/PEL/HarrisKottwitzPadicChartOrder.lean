import Langlands.Shimura.PEL.HarrisKottwitzChartGeneration
import Langlands.Shimura.PEL.HarrisKottwitzPadicSeparator
import Langlands.Shimura.Unitary.PadicUnitaryChartCoset

/-! # The right order from an unramified matrix chart -/
noncomputable section
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField TensorProduct Langlands.Shimura.KottwitzUnramified.PadicCharts

namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

open Langlands.Global.AdelicFunctoriality KottwitzUnramified KottwitzUnramified.PadicCharts

variable {p : ℕ} [Fact p.Prime] {E K A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (charts : PlaceCharts K A (rationalPrimePlace p) n) (σ : SecondKindInvolution E K A)

local notation "v" => rationalPrimePlace p
local notation "B" => (ℚ_[p] ⊗[ℚ] A)
local notation "M" => MatrixProduct K v n
local notation "S" => integralMatrixOrder p K n
local notation "ε" => padicMatrixChart charts
local notation "τ" => σ.rationalInvolution.baseChange ℚ_[p]
local notation "Lw" w => adicCompletion K (Subtype.val w)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The order on the rational algebra cut out by the integral chart. -/
def chartOrder : Subalgebra ℤ_[p] B :=
  (integralMatrixOrder p K n).comap ((ε).restrictScalars ℤ_[p]).toAlgHom

omit [IsTotallyComplex K] in
theorem mem_chartOrder (x : B) : x ∈ chartOrder charts ↔
    ∀ w i j, ε x w i j ∈ (Subtype.val w).adicCompletionIntegers K :=
  mem_integralMatrixOrder (ε x)

omit [IsTotallyComplex K] in
theorem chartOrder_fg : (chartOrder charts).toSubmodule.FG := by
  let e := (ε).restrictScalars ℤ_[p]
  apply Submodule.fg_of_fg_map_injective (f := e.toLinearMap) e.injective
  have he : (chartOrder charts).toSubmodule.map e.toLinearMap = (S).toSubmodule := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨e.symm y, show e (e.symm y) ∈ S from (e.apply_symm_apply y).symm ▸ hy,
        e.apply_symm_apply y⟩
  rw [he]
  exact integralMatrixOrder_fg p K n

omit [IsTotallyComplex K] in
/-- Central elements have the same coordinates in any two families of place charts. -/
theorem chart_central (ψ : PlaceCharts K A v n) (x : B) (hc : ∀ a, Commute x a) :
    padicMatrixChart ψ x = ε x := by
  funext w
  have h : (ε x w) ∈ Set.range (Matrix.scalar (Fin n)) := by
    apply Matrix.mem_range_scalar_of_commute_single
    intro i j _
    have he := congrFun (congrArg (ε) (hc (chartUnit (ε).toRingEquiv i j)).eq.symm) w
    rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply] at he
    rw [show ε (chartUnit (ε).toRingEquiv i j) w = Matrix.single i j 1 from
      chartUnit_apply _ _ _ _] at he
    exact he
  obtain ⟨r, hr⟩ := h
  let f := (charts w).symm.trans (ψ w)
  have he : padicMatrixChart ψ x w = f (ε x w) := by
    change ψ w _ = ψ w ((charts w).symm (charts w _))
    rw [AlgEquiv.symm_apply_apply]
  rw [he, ← hr]
  exact f.commutes r

/-- The order itself has a central trace-one element separating conjugates. -/
def chartTraceOne (hu : IsUnramifiedAt v K) :
    CentralTraceOne (chartOrder charts) (integralAdjoint ℤ_[p] τ) := by
  let O := chartOrder charts
  have he : regularOrder O.toSubmodule = O := by
    ext x
    exact ⟨fun h => by simpa using h 1 O.one_mem, fun hx y hy => O.mul_mem hy hx⟩
  let t := padicSeparator charts σ hu O.toSubmodule (fun _ ha _ hx => O.mul_mem ha hx)
  let t' : CentralSeparator O (integralAdjoint ℤ_[p] τ) := he ▸ t
  letI : Module.Finite ℤ_[p] O := Module.Finite.of_fg (chartOrder_fg charts)
  exact t'.traceOne

variable {σ} (c : UnramifiedChart σ (rationalPrimePlace p) n)
set_option quotPrecheck false
local notation "e" => (padicMatrixChart c.charts).toRingEquiv

theorem chartUnit_adjoint (i j : Fin n) :
    integralAdjoint ℤ_[p] τ (chartUnit e i j) = chartUnit e j.rev i.rev := by
  apply (e).injective
  change padicMatrixInvolution σ c.charts (fun _ => Matrix.single i j 1) = _
  rw [padicMatrixInvolution_eq_transportedInvolution]
  funext w
  apply Matrix.ext; intro k l
  rw [c.involution_eq, chartUnit_apply]
  simp only [Matrix.single_apply, Fin.rev_eq_iff, and_comm (a := j = k.rev)]
  split_ifs <;> simp

theorem chartOrder_le_of_unitary (hu : IsUnramifiedAt v K) {N : Subalgebra ℤ_[p] B}
    (h : ContainsUnitary (chartOrder c.charts) N (integralAdjoint ℤ_[p] τ)) :
    chartOrder c.charts ≤ N := by
  exact ContainsUnitary.matrix_le e h (chartTraceOne c.charts σ hu)
    (fun w => (w.1.adicCompletionIntegers K).toSubring) (mem_chartOrder c.charts)
    (chartUnit_adjoint c)

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
