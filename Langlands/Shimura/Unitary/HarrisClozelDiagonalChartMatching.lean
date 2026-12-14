import Langlands.Shimura.Unitary.HarrisClozelChartSigns
import Langlands.Shimura.Unitary.HarrisClozelPlaceFibreCentralizers
import Langlands.Shimura.Unitary.HarrisClozelDivisionRationalGoodPlaces
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RingTheory.Polynomial.Tower

noncomputable section

open NumberField MeasureTheory Polynomial Langlands.CentralSimple Langlands.GroupScheme
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open scoped TensorProduct CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal KottwitzUnramified UnitaryFundamentalLemma
open CentralSimpleUnitaryData (unitaryLevel)

/-- Left multiplication by a scalar-extended element of a finite rational division algebra
is semisimple in characteristic zero. -/
theorem isSemisimple_mulLeft_diagonal {A L : Type} [DivisionRing A] [Algebra ℚ A]
    [FiniteDimensional ℚ A] [Field L] [Algebra ℚ L] (a : A) :
    Module.End.IsSemisimple (LinearMap.mulLeft L ((1 : L) ⊗ₜ[ℚ] a)) := by
  have hsep : (minpoly ℚ a).Separable := (minpoly.irreducible (IsIntegral.of_finite ℚ a)).separable
  have hroot : aeval ((1 : L) ⊗ₜ[ℚ] a) ((minpoly ℚ a).map (algebraMap ℚ L)) = 0 := by
    rw [aeval_map_algebraMap]
    change aeval (Algebra.TensorProduct.includeRight a : L ⊗[ℚ] A) (minpoly ℚ a) = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  change Module.End.IsSemisimple (Algebra.lmul L (L ⊗[ℚ] A) ((1 : L) ⊗ₜ[ℚ] a))
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (hsep.map (f := algebraMap ℚ L)).squarefree
  rw [aeval_algHom_apply, hroot, map_zero]


attribute [local instance high] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [DivisionRing A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [FiniteDimensional K A] [Algebra.IsCentral K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n) (p : ℕ) [Fact p.Prime]
  {a : Aˣ} (ha : a ∈ D.involution.unitary)

local notation "Fp" => BaseField p
local notation "P" => rationalPrimePlace p
local notation "U" => UnitaryPoints p D
local notation "H" => LinearPoints K n p

/-- The diagonal unitary point in the chart group. -/
def chartDiagonalUnitaryPoint (ha : a ∈ D.involution.unitary) : U :=
  (D.unitaryLocalPointsEquiv P).symm ⟨extendUnit (F := ℚ) Fp a, by
    rw [AlgebraInvolution.mem_unitary_iff]
    change (1 : Fp) ⊗ₜ[ℚ] a.val * (D.rationalInvolution.baseChange Fp) ((1 : Fp) ⊗ₜ[ℚ] a.val) = 1
    rw [AlgebraInvolution.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    change (1 : Fp) ⊗ₜ[ℚ] (a.val * D.involution a.val) = 1
    rw [(D.involution.mem_unitary_iff a).mp ha]
    rfl⟩

omit [IsScalarTower E K A] [FiniteDimensional K A] [Algebra.IsCentral K A] in
@[simp] theorem unitaryUnit_chartDiagonalUnitaryPoint :
    unitaryUnit p D (chartDiagonalUnitaryPoint D p ha) = extendUnit (F := ℚ) Fp a :=
  congrArg Subtype.val ((D.unitaryLocalPointsEquiv P).apply_symm_apply _)

omit [IsScalarTower E K A] [FiniteDimensional K A] [Algebra.IsCentral K A] in
theorem isUnitarySemisimple_chartDiagonalUnitaryPoint :
    IsUnitarySemisimple (chartDiagonalUnitaryPoint D p ha) := by
  unfold IsUnitarySemisimple
  rw [unitaryUnit_chartDiagonalUnitaryPoint]
  let : FiniteDimensional ℚ A := D.finite_rat
  exact isSemisimple_mulLeft_diagonal (L := Fp) a.val

variable [Algebra E (Adeles K)] [IsScalarTower E K (Adeles K)] [Algebra ℚ (Adeles E)]
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
  (hreg : JacquetLanglands.IsRegular K A a)

include hreg in
theorem isUnitaryRegular_chartDiagonalUnitaryPoint :
    IsUnitaryRegularSemisimple c (chartDiagonalUnitaryPoint D p ha) := by
  intro w
  have h := charpoly_chartEquiv_divisionRationalLocalPoint D c a w
  rw [affinePointsEquiv_divisionRationalLocalPoint] at h
  change (chartEquiv c.charts (unitaryUnit p D (chartDiagonalUnitaryPoint D p ha)).val w).charpoly.Separable
  rw [unitaryUnit_chartDiagonalUnitaryPoint]
  exact h.symm ▸ hreg.map

include hreg in
/-- The signed identity gives the unsigned chart comparison at each regular rational
unitary point of the division datum. -/
theorem isChartOrbitalMatch_diagonal
    {f : LevelHecke.LevelHeckeAlgebra ℚ (unitaryLevel c)}
    {φ : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p)}
    (hf : UnitaryStableMatching c f φ) (mH : Measure H) (mU : Measure U)
    [mH.IsHaarMeasure] [mU.IsHaarMeasure] [mH.IsMulRightInvariant] [mU.IsMulRightInvariant]
    (hH : mH (linearLevel K n p : Set H) = 1) (hU : mU (unitaryLevel c : Set U) = 1) :
    IsChartOrbitalMatch c (chartDiagonalUnitaryPoint D p ha) mH mU
      (complexHeckeFunction φ) (complexHeckeFunction f) := by
  let g := D.rationalInvolution.unitaryInclusion ⟨a, ha⟩
  have hc : ∀ x y : D.rationalInvolution.similitudeCentralizerAlgebra g, x * y = y * x := by
    intro x y
    apply Subtype.ext
    exact (commute_of_commute_regular hreg x.val y.val
      ((D.rationalInvolution.mem_similitudeCentralizerAlgebra_iff g _).1 x.property).symm
      ((D.rationalInvolution.mem_similitudeCentralizerAlgebra_iff g _).1 y.property).symm).eq
  have hg : unitaryUnit p D (chartDiagonalUnitaryPoint D p ha) =
      extendUnit (F := ℚ) Fp (D.rationalInvolution.underlyingUnit g) := unitaryUnit_chartDiagonalUnitaryPoint D p ha
  have ht : HasCommutativeTestCentralizers (chartDiagonalUnitaryPoint D p ha) :=
    fun R => commute_of_testUnit_diagonal D g hg hc R
  have hD : D.IsDivision := fun x hx => isUnit_iff_ne_zero.mpr hx
  exact isChartOrbitalMatch_of_signed c (isUnitaryRegular_chartDiagonalUnitaryPoint D p ha c hreg)
    ht (isUnitarySemisimple_chartDiagonalUnitaryPoint D p ha)
    (hasCommutativeModel_diagonal D g hD hc hg) hf mH mU hH hU

end Langlands.Shimura.HarrisClozel
