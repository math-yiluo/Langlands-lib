import Langlands.Shimura.PEL.HarrisKottwitzRegularIntegralChartConjugacy
import Langlands.Shimura.PEL.HarrisKottwitzRegularTriples
import Langlands.Shimura.Unitary.HarrisClozelDivisionRationalGoodPlaces

/-! # Integral local conjugators at almost every rational prime -/

noncomputable section

open NumberField (IsTotallyReal IsTotallyComplex RingOfIntegers)
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Polynomial
open Langlands.CentralSimple Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.FiniteAlgebraAdelicCoordinates
open Langlands.Shimura.HarrisClozel
open scoped TensorProduct NumberField

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution KottwitzUnramified KottwitzUnramified.PadicCharts

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A] [FiniteDimensional F A] {n : ℕ}
  (D : CentralSimpleUnitaryData E F A n)

local instance (priority := 2000) regularChartCompletionAlgebra (q : FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ q) :=
  HeightOneSpectrum.instAlgebraAdicCompletion (RingOfIntegers ℚ) ℚ q

local notation "s" => D.rationalInvolution
local notation "Af" => FiniteAdeles ℚ
local notation "sAf" => (s).baseChange Af
local notation "sQ" q:max => (s).baseChange (FiniteCompletion ℚ q)
local notation "qUnit" q:max x:max => (sQ q).underlyingUnit ((s).finiteLocalMap q x)
local notation "b" => divisionIntegralBasis F A
local notation "atFinite" => (s).finiteAdelicDiagonal

/-- The local similitudes admit a unitary conjugator in an unramified
matrix chart integral in the rational basis `divisionIntegralBasis`. -/
def HasIntegralUnitaryChartConjugatorAt (x y : (s).FiniteAdelicPoints) (q : FinitePlace ℚ) :
    Prop :=
  ∃ c : UnramifiedChart D.toSecondKindInvolution q n, c.isIntegralIn b ∧
    ∃ u ∈ (sQ q).unitary, u ∈ chartIntegralUnits c.charts ∧
      u⁻¹ * qUnit q x * u = qUnit q y

omit [IsScalarTower E F A] in
private theorem eventually_chartIntegralUnits (x : (s).FiniteAdelicPoints) :
    ∀ᶠ q : FinitePlace ℚ in cofinite,
      ∀ (c : UnramifiedChart D.toSecondKindInvolution q n), c.isIntegralIn b →
        qUnit q x ∈ chartIntegralUnits c.charts := by
  have hint (z : Af ⊗[ℚ] A) : ∀ᶠ q : FinitePlace ℚ in cofinite,
      ∀ i, ((b).baseChange (FiniteCompletion ℚ q)).repr (evalTensor q z) i ∈
        q.adicCompletionIntegers ℚ := by
    apply eventually_all.mpr
    intro i
    simp only [evalTensor, ReducedNorm.coordinates_naturality]
    exact (((b).baseChange Af).repr z i).2
  let g := (sAf).underlyingUnit x
  filter_upwards [hint g.val, hint (g⁻¹).val] with q h₁ h₂ c hc
  rw [mem_chartIntegralUnits, hc, hc]
  exact ⟨h₁, h₂⟩

omit [IsScalarTower E F A] [Module.Finite ℚ A] in
private theorem charpoly_chartEquiv_extendUnit {q : FinitePlace ℚ}
    (c : UnramifiedChart D.toSecondKindInvolution q n) (a : Aˣ)
    (w : FinitePlacesAbove F q) :
    letI := D.central
    letI := D.simple
    (chartEquiv c.charts (extendUnit (FiniteCompletion ℚ q) a).val w).charpoly =
      (reducedCharpoly F A (a : A)).map (algebraMap F (w.1.adicCompletion F)) := by
  let := D.central
  let := D.simple
  have hdim : reducedDegree F A = n := by
    change Nat.sqrt (Module.finrank F A) = n
    rw [D.dimension, pow_two, Nat.sqrt_eq]
  have h : chartEquiv c.charts (extendUnit (FiniteCompletion ℚ q) a).val w =
      c.charts w (1 ⊗ₜ[F] (a : A)) :=
    congrArg (c.charts w) ((PlaceTensor.placeTensorEquiv_tmul q A
      (1 : FiniteCompletion ℚ q) (a : A) w).trans (by rw [_root_.map_one]))
  let e := (c.charts w).trans (Matrix.reindexAlgEquiv (w.1.adicCompletion F)
    (w.1.adicCompletion F) (finCongr hdim.symm))
  rw [h, reducedCharpoly_map_chart F A e]
  change _ = (Matrix.reindex (finCongr hdim.symm) (finCongr hdim.symm)
    (c.charts w (1 ⊗ₜ[F] (a : A)))).charpoly
  rw [Matrix.charpoly_reindex]

set_option maxRecDepth 1024 in
/-- A regular rational similitude and a finite adelic similitude with equal
multipliers and conjugate ambient local units admit integral unitary chart
conjugators at almost every rational prime. -/
theorem eventually_hasIntegralUnitaryChartConjugatorAt (γ : (s).similitudes)
    (hreg : PEL.KottwitzPointCount.IsRegularRational D γ) (y : (s).FiniteAdelicPoints)
    (hm : Points.multiplier s Af (atFinite γ) = Points.multiplier s Af y)
    (hconj : ∀ q : FinitePlace ℚ, IsConj (qUnit q (atFinite γ)) (qUnit q y)) :
    ∀ᶠ q : FinitePlace ℚ in cofinite, D.HasIntegralUnitaryChartConjugatorAt (atFinite γ) y q := by
  let := D.central
  let := D.simple
  let : Algebra E (Adeles F) := Algebra.compHom (Adeles F) (algebraMap E F)
  let : IsScalarTower E F (Adeles F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra ℚ (Adeles E) := Algebra.compHom (Adeles E) (algebraMap ℚ E)
  let a := (s).underlyingUnit γ
  let P := reducedCharpoly F A (a : A)
  let r := P.resultant P.derivative
  have hr₀ : r ≠ 0 := resultant_derivative_ne_zero (reducedCharpoly_monic F A _) hreg
  have hr := eventually_all_placesAbove (eventually_integralCoefficients r⁻¹)
  filter_upwards [eventually_integralUnramifiedChart D, hr,
    D.eventually_chartIntegralUnits (atFinite γ), D.eventually_chartIntegralUnits y]
    with q ⟨hunr, c, hc⟩ hrq hγ hy
  obtain ⟨p, _, rfl⟩ := exists_eq_rationalPrimePlace q
  let q := rationalPrimePlace p
  let γq := qUnit q (atFinite γ)
  let yq := qUnit q y
  let γM := Units.mapEquiv (chartEquiv c.charts).toMulEquiv γq
  have hγq : γq = extendUnit (FiniteCompletion ℚ q) a := by
    dsimp only [γq]
    rw [finiteLocalMap_diagonal]
    rfl
  have hγM : IsIntegralRegular γM := by
    have hInt := (mem_chartIntegralUnits_iff_integralMatrixUnits c _).mp (hγ c hc)
    rw [mem_integralMatrixUnits] at hInt
    intro w
    refine ⟨⟨hInt.1 w, hInt.2 w⟩, ?_⟩
    have hP : ((γM : MatrixProduct F q n) w).charpoly =
        P.map (algebraMap F (w.1.adicCompletion F)) := by
      change (chartEquiv c.charts γq.val w).charpoly = _
      rw [hγq]
      exact D.charpoly_chartEquiv_extendUnit c a w
    apply separable_charpoly_integralMatrixOf
    · rw [hP, resultant_derivative_map (algebraMap F (w.1.adicCompletion F)).injective]
      exact (_root_.map_ne_zero _).mpr hr₀
    · rw [hP, resultant_derivative_map (algebraMap F (w.1.adicCompletion F)).injective, ← map_inv₀]
      exact hrq w
  let m := Points.multiplier s (FiniteCompletion ℚ q) ((s).finiteLocalMap q (atFinite γ))
  have hmq : Points.multiplier s (FiniteCompletion ℚ q) ((s).finiteLocalMap q y) = m :=
    congrArg (Units.map (finiteEvaluation q).toMonoidHom) hm.symm
  have hadjoint (z : (s).Points (FiniteCompletion ℚ q)) :
      ((sQ q).units ((sQ q).underlyingUnit z) * (sQ q).underlyingUnit z).val =
        algebraMap (FiniteCompletion ℚ q) _ (Points.multiplier s _ z).val := by
    let g := (sQ q).underlyingUnit z
    let c := Points.multiplier s (FiniteCompletion ℚ q) z
    have h : g * (sQ q).units g = scalarUnits c :=
      ((sQ q).mem_similitudes_iff_units z.val).mp z.property
    have h' : (sQ q).units g * g = scalarUnits c := by
      rw [eq_inv_mul_of_mul_eq h, mul_assoc, (scalarUnits_commute c g).eq,
        ← mul_assoc, inv_mul_cancel, one_mul]
    exact congrArg Units.val h'
  have h₁ := hadjoint ((s).finiteLocalMap q (atFinite γ))
  have h₂ := hadjoint ((s).finiteLocalMap q y)
  change ((sQ q).units yq * yq).val =
    algebraMap (FiniteCompletion ℚ q) _ (Points.multiplier s _ ((s).finiteLocalMap q y)).val at h₂
  rw [hmq] at h₂
  exact ⟨c, hc, exists_unitary_chartIntegral_conj_eq_of_same_multiplier
    c hunr hγM (hy c hc) (m : FiniteCompletion ℚ q) h₁ h₂ (hconj q)⟩

end Langlands.Shimura.CentralSimpleUnitaryData
