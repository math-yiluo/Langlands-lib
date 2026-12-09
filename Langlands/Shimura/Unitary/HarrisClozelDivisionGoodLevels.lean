import Langlands.Shimura.Unitary.HarrisClozelDivisionChartLevels
import Langlands.Global.FiniteAlgebraAdelicCoordinates

/-! # Uniformly integral good levels of the Harris division group over `ℚ`

For two bases `b`, `b'` of a finite-dimensional vector space `A` over a number field `K`, the
`b`-coordinates of an element of `K_v ⊗_K A` are linear combinations of its `b'`-coordinates with
coefficients in `K`. These coefficients are integral at almost every finite place, so there
integrality of the `b'`-coordinates implies integrality of the `b`-coordinates
(`eventually_baseChange_repr_integral`).

For the Harris division group `G_ℚ` over `ℚ`, a finite place `q` is good
(`IsDivisionGoodPlace D q`) when the CM field is unramified at `q` and some unramified chart at `q`
is integral in the rational basis `divisionIntegralBasis F A`. The family `divisionGoodLevels D`
takes the chart level of a chosen such chart at every good place and the whole group elsewhere.
All but finitely many finite places are good, and the family is uniformly integral
(`isUniformlyIntegral_divisionGoodLevels`). -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme
open scoped TensorProduct CategoryTheory.MonObj NumberField

namespace Langlands.Shimura.HarrisClozel

open KottwitzUnramified KottwitzUnramified.PadicCharts

section BasisChange

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
  {I J : Type*} [Fintype J] (b : Module.Basis I K A) (b' : Module.Basis J K A)

/-- The `b`-coordinates of `x ∈ R ⊗_K A` in terms of its `b'`-coordinates. -/
theorem baseChange_repr_eq_sum {R : Type*} [CommRing R] [Algebra K R] (x : R ⊗[K] A) (i : I) :
    (b.baseChange R).repr x i =
      ∑ j, (b'.baseChange R).repr x j * algebraMap K R (b.repr (b' j) i) := by
  conv_lhs => rw [← (b'.baseChange R).sum_repr x]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    Module.Basis.baseChange_apply, Module.Basis.baseChange_repr_tmul, smul_eq_mul,
    Algebra.smul_def, mul_one]

variable [NumberField K] [Fintype I]

/-- **Change of basis at almost every place.** For all but finitely many finite places `v` of
`K`, an element of `K_v ⊗_K A` whose `b'`-coordinates are integral has integral
`b`-coordinates. -/
theorem eventually_baseChange_repr_integral :
    ∀ᶠ v : Global.FinitePlace K in cofinite, ∀ x : v.adicCompletion K ⊗[K] A,
      (∀ j, (b'.baseChange (v.adicCompletion K)).repr x j ∈ v.adicCompletionIntegers K) →
      ∀ i, (b.baseChange (v.adicCompletion K)).repr x i ∈ v.adicCompletionIntegers K := by
  have h : ∀ᶠ v : Global.FinitePlace K in cofinite, ∀ i j,
      algebraMap K (v.adicCompletion K) (b.repr (b' j) i) ∈ v.adicCompletionIntegers K :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (algebraMap K (FiniteAdeles K) (b.repr (b' j) i)).2
  filter_upwards [h] with v hv x hx i
  rw [baseChange_repr_eq_sum b b']
  exact sum_mem fun j _ => mul_mem (hx j) (hv i j)

end BasisChange

section GoodLevels

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "GQ" => divisionRationalGroup D

variable (F A) in
/-- The rational basis of `A` made of an integral basis of `F` times `Module.finBasis F A`. -/
abbrev divisionIntegralBasis := (integralBasis F).smulTower (Module.finBasis F A)

/-- A finite place `q` of `ℚ` is good for `D` when `F` is unramified at `q` and some unramified
chart at `q` is integral in `divisionIntegralBasis F A`. -/
def IsDivisionGoodPlace (q : Global.FinitePlace ℚ) : Prop :=
  IsUnramifiedAt q F ∧
    ∃ c : UnramifiedChart D.toSecondKindInvolution q n, c.isIntegralIn (divisionIntegralBasis F A)

/-- All but finitely many finite places of `ℚ` are good. -/
theorem eventually_isDivisionGoodPlace :
    ∀ᶠ q : Global.FinitePlace ℚ in cofinite, IsDivisionGoodPlace D q :=
  eventually_integralUnramifiedChart D

/-- The chosen integral chart at a good place. -/
def divisionGoodChart {q : Global.FinitePlace ℚ} (hq : IsDivisionGoodPlace D q) :
    UnramifiedChart D.toSecondKindInvolution q n :=
  hq.2.choose

theorem divisionGoodChart_isIntegralIn {q : Global.FinitePlace ℚ} (hq : IsDivisionGoodPlace D q) :
    (divisionGoodChart D hq).isIntegralIn (divisionIntegralBasis F A) :=
  hq.2.choose_spec

open Classical in
/-- The good levels of `G_ℚ`: the chart level of the chosen integral chart at a good finite
place, and the whole group at the other places. -/
def divisionGoodLevels : ∀ i : Place ℚ, Subgroup (PlaceGroupPoints ℚ GQ i)
  | .inl _ => ⊤
  | .inr q => if hq : IsDivisionGoodPlace D q then
      divisionRationalChartLevel D (divisionGoodChart D hq) else ⊤

theorem divisionGoodLevels_of_isDivisionGoodPlace {q : Global.FinitePlace ℚ}
    (hq : IsDivisionGoodPlace D q) :
    divisionGoodLevels D (.inr q) = divisionRationalChartLevel D (divisionGoodChart D hq) := by
  classical
  simp only [divisionGoodLevels, hq, ↓reduceDIte]

/-- **The good levels are uniformly integral.** -/
theorem isUniformlyIntegral_divisionGoodLevels :
    IsUniformlyIntegral ℚ GQ (divisionGoodLevels D) := by
  have : FiniteDimensional ℚ A := Module.Finite.trans F A
  apply FiniteAlgebraAdelicCoordinates.isUniformlyIntegral_of_coordinates D.rationalBasis
  filter_upwards [eventually_isDivisionGoodPlace D,
    eventually_baseChange_repr_integral D.rationalBasis (divisionIntegralBasis F A)]
    with q hq hb y hy
  rw [divisionGoodLevels_of_isDivisionGoodPlace D hq, mem_divisionRationalChartLevel_iff] at hy
  have hc := divisionGoodChart_isIntegralIn D hq
  exact ⟨hb _ ((mem_divisionChartOrder_iff D _ _ hc _).mp hy.1),
    hb _ ((mem_divisionChartOrder_iff D _ _ hc _).mp hy.2)⟩

end GoodLevels

end Langlands.Shimura.HarrisClozel
