import Langlands.Shimura.Unitary.HarrisClozelUnitaryGoodLevels

/-! # Coset conditions on a regular conjugacy fibre of the rational unitary group

Let `a ∈ Aˣ` have separable reduced characteristic polynomial. At all but finitely many finite
places `q` of `ℚ`, every point of the good level of the rational unitary group `G₀(ℚ_q)` whose
image in `G_ℚ(ℚ_q)` is conjugate to the point with coordinates `1 ⊗ a` satisfies the coset
condition for the good level. Outside a finite set of places depending only on `a`, these local
conditions glue to the coset condition for the good units of `G₀(𝔸_ℚ)^T`. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Polynomial
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.TraceFormula Langlands.CentralSimple
open scoped TensorProduct CategoryTheory.MonObj NumberField

namespace Langlands.Shimura.HarrisClozel

open KottwitzUnramified KottwitzUnramified.PadicCharts CentralSimpleUnitaryData
open UnitaryFundamentalLemma

section UnitaryFibre

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "GQ" => divisionRationalGroup D
local notation "G₀" => D.rationalUnitaryGroupScheme

/-- The characteristic polynomial at a place `w ∣ p` of the matrix coordinates of a conjugate
`g⁻¹ (1 ⊗ a) g` in `G_ℚ(ℚ_p)` is the image of the reduced characteristic polynomial of `a`. -/
theorem charpoly_divisionRationalChartUnits_conj [Algebra.IsCentral F A] [IsSimpleRing A]
    {p : ℕ} [Fact p.Prime] (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
    (a : Aˣ) (g : PlaceGroupPoints ℚ GQ (.inr (rationalPrimePlace p)))
    (w : FinitePlacesAbove F (rationalPrimePlace p)) :
    (((divisionRationalChartUnits D c
        (g⁻¹ * divisionRationalLocalPoint D (.inr (rationalPrimePlace p)) a * g) :
          LinearPoints F n p) : MatrixProduct F (rationalPrimePlace p) n) w).charpoly =
      (reducedCharpoly F A (a : A)).map (algebraMap F (w.1.adicCompletion F)) := by
  set u := divisionRationalChartUnits D c
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Pi.mul_apply, Pi.mul_apply,
    Matrix.charpoly_mul_comm, ← mul_assoc]
  have h1 : ((u g : LinearPoints F n p) : MatrixProduct F (rationalPrimePlace p) n) w *
      (((u g)⁻¹ : LinearPoints F n p) : MatrixProduct F (rationalPrimePlace p) n) w = 1 := by
    rw [← Pi.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, Pi.one_apply]
  rw [h1, one_mul]
  exact charpoly_chartEquiv_divisionRationalLocalPoint D c a w

/-- **The local coset condition on a regular conjugacy fibre.** Let `a ∈ Aˣ` have separable
reduced characteristic polynomial over `F`. At all but finitely many finite places `q` of `ℚ`,
every `y` in the good level of `G₀(ℚ_q)` whose image in `G_ℚ(ℚ_q)` is conjugate to the point with
coordinates `1 ⊗ a` satisfies the coset condition for the good level. -/
theorem eventually_isTwistedCosetCondition_unitaryGoodLevels
    [Algebra.IsCentral F A] [IsSimpleRing A] (a : Aˣ)
    (hreg : (reducedCharpoly F A (a : A)).Separable) :
    ∀ᶠ q : Global.FinitePlace ℚ in cofinite, ∀ y ∈ unitaryGoodLevels D (.inr q),
      (∃ g : PlaceGroupPoints ℚ GQ (.inr q),
        (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ (.inr q)) y =
          g⁻¹ * divisionRationalLocalPoint D (.inr q) a * g) →
      IsTwistedCosetCondition (MonoidHom.id _) y
        (unitaryGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ G₀ (.inr q))) := by
  set r := (reducedCharpoly F A (a : A)).resultant (derivative (reducedCharpoly F A (a : A)))
  have hr0 : r ≠ 0 := resultant_derivative_ne_zero (reducedCharpoly_monic F A _) hreg
  have hr := eventually_all_placesAbove (eventually_integralCoefficients r⁻¹)
  filter_upwards [eventually_isDivisionGoodPlace D, hr] with q hq hrq y hmem hconj
  obtain ⟨g, hg⟩ := hconj
  obtain ⟨p, _, rfl⟩ := exists_eq_rationalPrimePlace q
  set c := divisionGoodChart D hq
  have hδ : divisionRationalChartUnits D c
      ((G₀).affinePointsTarget (unitaryDivisionInclusion D)
        (placeCompletion ℚ (.inr (rationalPrimePlace p))) y) ∈ linearLevel F n p := by
    rw [mem_unitaryGoodLevels, divisionGoodLevels_of_isDivisionGoodPlace D hq] at hmem
    exact (mem_divisionRationalChartLevel_iff_linearLevel D c _).mp hmem
  have hpt : pointUnit c.charts (D.unitaryLocalInclusion (rationalPrimePlace p) y) =
      divisionRationalChartUnits D c
        ((G₀).affinePointsTarget (unitaryDivisionInclusion D)
          (placeCompletion ℚ (.inr (rationalPrimePlace p))) y) := by
    apply Units.ext
    rw [pointUnit_val]
    change _ = chartEquiv c.charts (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis
      (placeCompletion ℚ (.inr (rationalPrimePlace p)))
      ((G₀).affinePointsTarget (unitaryDivisionInclusion D)
        (placeCompletion ℚ (.inr (rationalPrimePlace p))) y) :
          placeCompletion ℚ (.inr (rationalPrimePlace p)) ⊗[ℚ] A)
    rw [affinePointsEquiv_unitaryDivisionInclusion_inr]
  rw [hg] at hδ hpt
  rw [unitaryGoodLevels_of_isDivisionGoodPlace D hq]
  refine isTwistedCosetCondition_unitaryLevel D c hq.1 ?_
  rw [hpt]
  intro w
  rw [linearLevel_eq_integralMatrixUnits, mem_integralMatrixUnits] at hδ
  refine ⟨⟨fun i j => hδ.1 w i j, fun i j => hδ.2 w i j⟩, ?_⟩
  have hres : ((((divisionRationalChartUnits D c
      (g⁻¹ * divisionRationalLocalPoint D (.inr (rationalPrimePlace p)) a * g) :
        LinearPoints F n p) : MatrixProduct F (rationalPrimePlace p) n) w).charpoly).resultant
        (derivative ((((divisionRationalChartUnits D c
          (g⁻¹ * divisionRationalLocalPoint D (.inr (rationalPrimePlace p)) a * g) :
            LinearPoints F n p) : MatrixProduct F (rationalPrimePlace p) n) w).charpoly)) =
      algebraMap F (w.1.adicCompletion F) r := by
    rw [charpoly_divisionRationalChartUnits_conj D c a g w,
      resultant_derivative_map (algebraMap F (w.1.adicCompletion F)).injective]
  apply separable_charpoly_integralMatrixOf
  · rw [hres]
    exact (_root_.map_ne_zero _).mpr hr0
  · rw [hres, ← map_inv₀]
    exact hrq w

/-- **The conjugacy fibre outside `T`.** An element `δ ∈ G₀(𝔸_ℚ)^T` lies in the conjugacy fibre
of `a ∈ Aˣ` outside `T` when, at every place `i ∉ T`, the image of its component `δ_i` in
`G_ℚ(ℚ_i)` is conjugate in `G_ℚ(ℚ_i)` to the point with coordinates `1 ⊗ a`. -/
def IsUnitaryConjugateFibreAway (T : Finset (Place ℚ)) (a : Aˣ) (δ : awayKernel ℚ G₀ T) :
    Prop :=
  ∀ i ∉ T, ∃ g : PlaceGroupPoints ℚ GQ i,
    (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ i)
        (atPlace ℚ G₀ i (δ : AdelicGroupPoints ℚ G₀)) =
      g⁻¹ * divisionRationalLocalPoint D i a * g

/-- **The coset condition on a regular conjugacy fibre away from a finite set.** Let `a ∈ Aˣ`
have separable reduced characteristic polynomial over `F`. There is a finite set `S` of places of
`ℚ` such that for every finite `T ⊇ S` and every `δ` in the good units of `G₀(𝔸_ℚ)^T` lying in
the conjugacy fibre of `a` outside `T`, `δ` satisfies the coset condition for the good units. -/
theorem exists_finset_isTwistedCosetCondition_unitaryAwayUnits
    [Algebra.IsCentral F A] [IsSimpleRing A] (a : Aˣ)
    (hreg : (reducedCharpoly F A (a : A)).Separable) :
    ∃ S : Finset (Place ℚ), ∀ T : Finset (Place ℚ), S ⊆ T → ∀ δ : awayKernel ℚ G₀ T,
      δ ∈ unitaryAwayUnits D T → IsUnitaryConjugateFibreAway D T a δ →
      IsTwistedCosetCondition (MonoidHom.id (awayKernel ℚ G₀ T)) δ
        (unitaryAwayUnits D T : Set (awayKernel ℚ G₀ T)) := by
  have hfin := Filter.eventually_cofinite.mp
    (eventually_isTwistedCosetCondition_unitaryGoodLevels D a hreg)
  refine ⟨((Set.finite_range (Sum.inl : Global.InfinitePlace ℚ → Place ℚ)).union
    (hfin.image (Sum.inr : Global.FinitePlace ℚ → Place ℚ))).toFinset,
    fun T hST δ hmem hconj => ?_⟩
  have hcos : ∀ i ∉ T, IsTwistedCosetCondition (MonoidHom.id (PlaceGroupPoints ℚ G₀ i))
      (atPlace ℚ G₀ i (δ : AdelicGroupPoints ℚ G₀))
      (unitaryGoodLevels D i : Set (PlaceGroupPoints ℚ G₀ i)) := by
    intro i hi
    rcases i with w | q
    · exact (hi (hST (by
        rw [Set.Finite.mem_toFinset]
        exact Or.inl ⟨w, rfl⟩))).elim
    · by_cases hq : ∀ y ∈ unitaryGoodLevels D (.inr q),
          (∃ g : PlaceGroupPoints ℚ GQ (.inr q),
            (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ (.inr q)) y =
              g⁻¹ * divisionRationalLocalPoint D (.inr q) a * g) →
          IsTwistedCosetCondition (MonoidHom.id _) y
            (unitaryGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ G₀ (.inr q)))
      · exact hq _ (hmem _ hi) (hconj _ hi)
      · exact (hi (hST (by
          rw [Set.Finite.mem_toFinset]
          exact Or.inr ⟨q, hq, rfl⟩))).elim
  have h := isTwistedCosetCondition_awayUnit (unitaryGoodLevels D)
    (MonoidHom.id (AdelicGroupPoints ℚ G₀)) (fun i => MonoidHom.id (PlaceGroupPoints ℚ G₀ i))
    (fun _ _ => rfl) (isUniformlyIntegral_unitaryGoodLevels D) δ hcos
  have he : awayKernelTwist (T := T) (MonoidHom.id (AdelicGroupPoints ℚ G₀))
      (fun i => MonoidHom.id (PlaceGroupPoints ℚ G₀ i)) (fun _ _ => rfl) =
        MonoidHom.id (awayKernel ℚ G₀ T) := by
    ext x
    rfl
  rw [he] at h
  exact h

end UnitaryFibre

end Langlands.Shimura.HarrisClozel
