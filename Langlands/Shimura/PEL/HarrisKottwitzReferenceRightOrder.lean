import Langlands.Shimura.PEL.HarrisKottwitzPadicChartOrder
import Langlands.Shimura.PEL.HarrisKottwitzGoodPrimeLevel
import Langlands.Shimura.PEL.HarrisKottwitzCompletedOrder

/-! # The right order of the Harris reference lattice -/
noncomputable section
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped TensorProduct Langlands.Shimura.KottwitzUnramified.PadicCharts
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalTuple
open KottwitzUnramified KottwitzUnramified.PadicCharts
open private CentralSimpleUnitaryData.padicMatrixChart_localPoint from
  Langlands.Shimura.PEL.HarrisKottwitzGoodPrimeLevel
private local instance (v : Langlands.Global.FinitePlace ℚ) : Algebra ℚ (v.adicCompletion ℚ) :=
  instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

variable {E K A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] [Algebra L K] {τ₀ : L →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L K) τ₀)}
  {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}

local notation "v" => rationalPrimePlace p
local notation "B" => (ℚ_[p] ⊗[ℚ] A)
variable (Kp : PrimeLocalHyperspecialLevel D C p Dat)
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
local notation "τ" => D.rationalInvolution.baseChange ℚ_[p]
local notation "O" => chartOrder c.charts
local notation "N" => regularOrder Dat.lattice

private theorem chartCentral_mem (x : B) (hx : x ∈ O) (hc : ∀ a, Commute x a) : x ∈ N := by
  intro y hy
  rw [← (hc y).eq]
  let r := Dat.completedOrderChart c.charts
  apply Dat.mul_mem_of_completedOrderSpan Dat.lattice Dat.order_mul_mem_lattice _ hy
  rw [← r.mem_iff, chart_central c.charts r.charts x hc]
  exact hx

private theorem chartUnitary_mem (he : c.level = Kp.level.subgroup)
    (u : B) (hu : u ∈ O) (hv : τ u ∈ O) (ha : u * τ u = 1) (hb : τ u * u = 1) : u ∈ N := by
  let z : D.rationalInvolution.Points ℚ_[p] :=
    ⟨(⟨u, τ u, ha, hb⟩, 1), ((τ).mem_similitudes_iff _).mpr (by
      change u * τ u = algebraMap ℚ_[p] B 1
      rw [ha, map_one])⟩
  let f := D.rationalInvolution.pointsEquiv (rationalPlaceCompletionEquiv p).toAlgEquiv
  let g := f.symm z
  have hg : f g = z := f.apply_symm_apply _
  have he₁ : localPointAtPadic D p g = u := congrArg (fun y => y.val.1.val) hg
  have he₂ : localPointAtPadic D p g⁻¹ = τ u := by
    change (f g⁻¹).val.1.val = _
    rw [map_inv, hg]
    rfl
  have hg' : g ∈ Kp.level.subgroup := by
    rw [← he, c.mem_level, ← map_inv, ← CentralSimpleUnitaryData.padicMatrixChart_localPoint D p c g,
      ← CentralSimpleUnitaryData.padicMatrixChart_localPoint D p c g⁻¹, he₁, he₂, mem_integralMatrices, mem_integralMatrices]
    exact ⟨(mem_chartOrder c.charts _).mp hu, (mem_chartOrder c.charts _).mp hv⟩
  have hm := (Kp.stabilizer g).mp hg'
  rw [he₁] at hm
  intro x hx
  change x * u ∈ (Dat.lattice : Set B)
  rw [← hm]
  exact ⟨x, hx, rfl⟩

/-- The order defined by the level chart is the entire right order of the
reference lattice, even if the left order uses different charts. -/
theorem referenceRightOrder_eq (he : c.level = Kp.level.subgroup) : N = O := by
  have h : O ≤ N := chartOrder_le_of_unitary c Kp.hyperspecial.1
    ⟨chartCentral_mem (Dat := Dat) c, chartUnitary_mem Kp c he⟩
  let : Module.Finite ℤ_[p] Dat.lattice := Module.Finite.of_fg Dat.lattice_fg
  let := regularOrder_finite Dat.lattice Dat.lattice_span
  have hfg : (N).toSubmodule.FG := Module.Finite.iff_fg.mp inferInstance
  let e := (padicMatrixChart c.charts).restrictScalars ℤ_[p]
  let S := (N).map e.toAlgHom
  have hs : integralMatrixOrder p K n ≤ S := by
    intro y hy
    refine ⟨e.symm y, h ?_, e.apply_symm_apply y⟩
    change e (e.symm y) ∈ integralMatrixOrder p K n
    rwa [e.apply_symm_apply]
  apply le_antisymm _ h
  intro x hx
  exact integralMatrixOrder_maximal p S hs (hfg.map e.toLinearMap) ⟨x, hx, rfl⟩

/-- Matrix coordinates for the right order. -/
def referenceRightCoordinates (he : c.level = Kp.level.subgroup) :
    N ≃ₐ[ℤ_[p]] integralMatrixOrder p K n := by
  let e := (padicMatrixChart c.charts).restrictScalars ℤ_[p]
  have h (x : B) : x ∈ N ↔ e x ∈ integralMatrixOrder p K n := by
    rw [referenceRightOrder_eq Kp c he]
    rfl
  have heq : (N).map e.toAlgHom = integralMatrixOrder p K n := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (h x).mp hx
    · intro hy
      exact ⟨e.symm y, (h _).mpr (by rwa [e.apply_symm_apply]), e.apply_symm_apply y⟩
  exact (e.subalgebraMap (N)).trans (Subalgebra.equivOfEq _ _ heq)

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
