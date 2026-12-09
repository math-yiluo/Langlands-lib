import Langlands.Shimura.Unitary.HarrisClozelDivisionAwayUnits

/-! # Twisted coset conditions on a regular twisted norm fibre of the Harris division group

Let `N` be a unit of `A` with separable reduced characteristic polynomial over `F`. At all but
finitely many finite places `q` of `ℚ`, every point `y` of the good level of `G_ℚ(ℚ_q)` whose
twisted norm `y θ(y)` is the point with coordinates `1 ⊗ N` satisfies the twisted coset
condition for the good level (`eventually_isTwistedCosetCondition_of_mul_localTwist`). The
components of every adelic point of `G_ℚ` lie in the good levels at almost all places
(`eventually_atPlace_mem_divisionGoodLevels`). Away from a finite set of places depending only on
`N`, the local conditions glue to the twisted coset condition for the good units of
`G_ℚ(𝔸_ℚ)^T` (`exists_finset_isTwistedCosetCondition_divisionAwayUnits_of_twistedNorm`). -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Polynomial
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.TraceFormula Langlands.CentralSimple
open scoped TensorProduct CategoryTheory.MonObj NumberField

namespace Langlands.Shimura.HarrisClozel

open KottwitzUnramified KottwitzUnramified.PadicCharts UnitaryFundamentalLemma

section Fibre

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "GQ" => divisionRationalGroup D

/-- **The local twisted coset condition on a regular fibre.** Let `N ∈ Aˣ` have separable
reduced characteristic polynomial over `F`. At all but finitely many finite places `q` of `ℚ`,
every point `y` of the good level with `y θ(y)` equal to the point with coordinates `1 ⊗ N`
satisfies the twisted coset condition for the good level. -/
theorem eventually_isTwistedCosetCondition_of_mul_localTwist
    [Algebra.IsCentral F A] [IsSimpleRing A] (N : Aˣ)
    (hreg : (reducedCharpoly F A (N : A)).Separable) :
    ∀ᶠ q : Global.FinitePlace ℚ in cofinite, ∀ y ∈ divisionGoodLevels D (.inr q),
      y * divisionRationalLocalTwist D (.inr q) y = divisionRationalLocalPoint D (.inr q) N →
      IsTwistedCosetCondition (divisionRationalLocalTwist D (.inr q)) y
        (divisionGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ GQ (.inr q))) := by
  set r := (reducedCharpoly F A (N : A)).resultant (derivative (reducedCharpoly F A (N : A)))
  have hr0 : r ≠ 0 := resultant_derivative_ne_zero (reducedCharpoly_monic F A _) hreg
  have hr := eventually_all_placesAbove (eventually_integralCoefficients r⁻¹)
  filter_upwards [eventually_isDivisionGoodPlace D, hr] with q hq hrq y hmem hy
  obtain ⟨p, _, rfl⟩ := exists_eq_rationalPrimePlace q
  set c := divisionGoodChart D hq
  rw [divisionGoodLevels_of_isDivisionGoodPlace D hq] at hmem ⊢
  have hδ : divisionRationalChartUnits D c y ∈ linearLevel F n p :=
    (mem_divisionRationalChartLevel_iff_linearLevel D c y).mp hmem
  refine isTwistedCosetCondition_divisionRationalChartLevel D c hq.1 ⟨hδ, fun w => ?_⟩
  have hN : twistedNorm c (divisionRationalChartUnits D c y) =
      divisionRationalChartUnits D c
        (divisionRationalLocalPoint D (.inr (rationalPrimePlace p)) N) := by
    rw [twistedNorm, ← divisionRationalChartUnits_localTwist, ← map_mul, hy]
  have hlev : twistedNorm c (divisionRationalChartUnits D c y) ∈ linearLevel F n p :=
    mul_mem hδ (chartTwist_mem_linearLevel c hδ)
  rw [linearLevel_eq_integralMatrixUnits, mem_integralMatrixUnits] at hlev
  refine ⟨⟨fun i j => hlev.1 w i j, fun i j => hlev.2 w i j⟩, ?_⟩
  have hres : ((((twistedNorm c (divisionRationalChartUnits D c y) : LinearPoints F n p) :
      MatrixProduct F (rationalPrimePlace p) n) w).charpoly).resultant
        (derivative (((twistedNorm c (divisionRationalChartUnits D c y) : LinearPoints F n p) :
          MatrixProduct F (rationalPrimePlace p) n) w).charpoly) =
      algebraMap F (w.1.adicCompletion F) r := by
    rw [hN]
    change (chartEquiv c.charts (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis
        (placeCompletion ℚ (.inr (rationalPrimePlace p)))
        (divisionRationalLocalPoint D (.inr (rationalPrimePlace p)) N) :
            placeCompletion ℚ (.inr (rationalPrimePlace p)) ⊗[ℚ] A) w).charpoly.resultant
        (derivative (chartEquiv c.charts (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis
          (placeCompletion ℚ (.inr (rationalPrimePlace p)))
          (divisionRationalLocalPoint D (.inr (rationalPrimePlace p)) N) :
              placeCompletion ℚ (.inr (rationalPrimePlace p)) ⊗[ℚ] A) w).charpoly) = _
    rw [charpoly_chartEquiv_divisionRationalLocalPoint D c _ w,
      resultant_derivative_map (algebraMap F (w.1.adicCompletion F)).injective]
  apply separable_charpoly_integralMatrixOf
  · rw [hres]
    exact (_root_.map_ne_zero _).mpr hr0
  · rw [hres, ← map_inv₀]
    exact hrq w

/-- The coordinates of the component at `v` of an adelic point, in a scalar-extended basis, are
the images under `𝔸_ℚ → ℚ_v` of its adelic coordinates. -/
theorem repr_affinePointsEquiv_atPlace {J : Type} (b' : Module.Basis J ℚ A) (v : Place ℚ)
    (y : AdelicGroupPoints ℚ GQ) (j : J) :
    (b'.baseChange (placeCompletion ℚ v)).repr
        (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v)
          (atPlace ℚ GQ v y) : placeCompletion ℚ v ⊗[ℚ] A) j =
      adeleProjection ℚ v ((b'.baseChange (Adeles ℚ)).repr
        (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (CommAlgCat.of ℚ (Adeles ℚ)) y :
          Adeles ℚ ⊗[ℚ] A) j) := by
  rw [affinePointsEquiv_atPlace, Units.coe_map]
  exact ReducedNorm.coordinates_naturality b' (adeleProjection ℚ v) _ j

/-- **Adelic points lie in the good levels at almost all places.** -/
theorem eventually_atPlace_mem_divisionGoodLevels (y : AdelicGroupPoints ℚ GQ) :
    ∀ᶠ q : Global.FinitePlace ℚ in cofinite,
      atPlace ℚ GQ (.inr q) y ∈ divisionGoodLevels D (.inr q) := by
  have : FiniteDimensional ℚ A := Module.Finite.trans F A
  have hint (z : AdelicGroupPoints ℚ GQ) := eventually_all.2 fun j =>
    FiniteAdeleRing.cofinite_mem_adicCompletionIntegers
      (((divisionIntegralBasis F A).baseChange (Adeles ℚ)).repr
        (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (CommAlgCat.of ℚ (Adeles ℚ)) z :
          Adeles ℚ ⊗[ℚ] A) j).2
  filter_upwards [eventually_isDivisionGoodPlace D, hint y, hint y⁻¹] with q hq h₁ h₂
  have hc := divisionGoodChart_isIntegralIn D hq
  rw [divisionGoodLevels_of_isDivisionGoodPlace D hq, mem_divisionRationalChartLevel_iff,
    Submonoid.mem_units_iff, Subring.mem_toSubmonoid, Subring.mem_toSubmonoid,
    mem_divisionChartOrder_iff D _ _ hc, mem_divisionChartOrder_iff D _ _ hc]
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rw [repr_affinePointsEquiv_atPlace]
    exact h₁ j
  · rw [← map_inv, ← map_inv, repr_affinePointsEquiv_atPlace]
    exact h₂ j

/-- **The twisted norm fibre outside `T`.** An element `δ ∈ G_ℚ(𝔸_ℚ)^T` lies in the twisted norm
fibre of `N ∈ Aˣ` outside `T` when, at every place `i ∉ T`, its component `δ_i` satisfies
`δ_i θ_i(δ_i) = 1 ⊗ N`, the point of `G_ℚ(ℚ_i)` with coordinates `1 ⊗ N`. -/
def IsDivisionTwistedNormFibreAway (T : Finset (Place ℚ)) (N : Aˣ) (δ : awayKernel ℚ GQ T) :
    Prop :=
  ∀ i ∉ T, atPlace ℚ GQ i (δ : AdelicGroupPoints ℚ GQ) *
      divisionRationalLocalTwist D i (atPlace ℚ GQ i (δ : AdelicGroupPoints ℚ GQ)) =
    divisionRationalLocalPoint D i N

/-- **The twisted coset condition on a regular fibre away from a finite set.** Let `N ∈ Aˣ` have
separable reduced characteristic polynomial over `F`. There is a finite set `S` of places of `ℚ`
such that for every finite `T ⊇ S` and every `δ ∈ G_ℚ(𝔸_ℚ)^T` in the good units whose components
outside `T` have twisted norm the point with coordinates `1 ⊗ N`, `δ` satisfies the twisted coset
condition for the good units of `G_ℚ(𝔸_ℚ)^T`. -/
theorem exists_finset_isTwistedCosetCondition_divisionAwayUnits_of_twistedNorm
    [Algebra.IsCentral F A] [IsSimpleRing A] (N : Aˣ)
    (hreg : (reducedCharpoly F A (N : A)).Separable) :
    ∃ S : Finset (Place ℚ), ∀ T : Finset (Place ℚ), S ⊆ T → ∀ δ : awayKernel ℚ GQ T,
      δ ∈ divisionAwayUnits D T → IsDivisionTwistedNormFibreAway D T N δ →
      IsTwistedCosetCondition (divisionAwayTwist D T) δ
        (divisionAwayUnits D T : Set (awayKernel ℚ GQ T)) := by
  have hfin := Filter.eventually_cofinite.mp
    (eventually_isTwistedCosetCondition_of_mul_localTwist D N hreg)
  refine ⟨((Set.finite_range (Sum.inl : Global.InfinitePlace ℚ → Place ℚ)).union
    (hfin.image (Sum.inr : Global.FinitePlace ℚ → Place ℚ))).toFinset,
    fun T hST δ hmem hnorm => ?_⟩
  refine isTwistedCosetCondition_awayUnit (divisionGoodLevels D) (divisionRationalAdelicTwist D)
    (divisionRationalLocalTwist D) (divisionRationalAdelicTwist_atPlace D)
    (isUniformlyIntegral_divisionGoodLevels D) δ fun i hi => ?_
  rcases i with w | q
  · exact (hi (hST (by
      rw [Set.Finite.mem_toFinset]
      exact Or.inl ⟨w, rfl⟩))).elim
  · by_cases hq : ∀ y ∈ divisionGoodLevels D (.inr q),
        y * divisionRationalLocalTwist D (.inr q) y = divisionRationalLocalPoint D (.inr q) N →
        IsTwistedCosetCondition (divisionRationalLocalTwist D (.inr q)) y
          (divisionGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ GQ (.inr q)))
    · exact hq _ (hmem _ hi) (hnorm _ hi)
    · exact (hi (hST (by
        rw [Set.Finite.mem_toFinset]
        exact Or.inr ⟨q, hq, rfl⟩))).elim

end Fibre

end Langlands.Shimura.HarrisClozel
