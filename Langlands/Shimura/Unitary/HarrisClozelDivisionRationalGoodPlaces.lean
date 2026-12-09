import Langlands.Shimura.Unitary.HarrisClozelDivisionGoodLevels
import Langlands.Algebra.ReducedCharpoly

/-! # Rational points of the Harris division group at almost all places

Let `a` be a unit of `A` whose twisted norm `a σ(a)⁻¹` has separable reduced characteristic
polynomial over `F`. At all but finitely many finite places `q` of `ℚ`, the point of `G_ℚ(ℚ_q)`
with coordinates `1 ⊗ a` lies in the good level `divisionGoodLevels D (.inr q)` and satisfies the
twisted coset condition for this level (`eventually_isTwistedCosetCondition_divisionGoodLevels`).

The separability input at a place `w` of `F` above `q` comes from the resultant of the reduced
characteristic polynomial with its derivative: a nonzero element of `F`, hence a unit at almost
every place, whose image is the resultant of the characteristic polynomial of the matrix
coordinate at `w` (`separable_charpoly_integralMatrixOf`,
`charpoly_chartEquiv_divisionRationalLocalPoint`). -/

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

section Resultant

/-- **Separability over a local subring from a unit resultant.** Let `g` be a matrix over a
field `L` with entries in a local subring `O`. If the resultant of the characteristic polynomial
of `g` with its derivative is nonzero and its inverse lies in `O`, then the
characteristic polynomial of `g` computed over `O` is separable. -/
theorem separable_charpoly_integralMatrixOf {L : Type*} [Field L] (O : Subring L)
    [IsLocalRing O] {n : ℕ} (g : Matrix (Fin n) (Fin n) L) (hg : ∀ i j, g i j ∈ O)
    (h0 : g.charpoly.resultant (derivative g.charpoly) ≠ 0)
    (h2 : (g.charpoly.resultant (derivative g.charpoly))⁻¹ ∈ O) :
    (integralMatrixOf O g hg).charpoly.Separable := by
  set χ := (integralMatrixOf O g hg).charpoly
  have hinj : Function.Injective (O.subtype : O →+* L) := Subtype.val_injective
  have hχ : χ.map O.subtype = g.charpoly := by
    rw [← Matrix.charpoly_map, integralMatrixOf_map]
  have hres : (O.subtype : O →+* L) (χ.resultant (derivative χ)) =
      g.charpoly.resultant (derivative g.charpoly) := by
    rw [← resultant_map_map, ← hχ, derivative_map, natDegree_map_eq_of_injective hinj,
      natDegree_map_eq_of_injective hinj]
  have hunit : IsUnit (χ.resultant (derivative χ)) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, h2⟩, Subtype.ext ?_⟩
    change (O.subtype : O →+* L) (χ.resultant (derivative χ)) * _ = 1
    rw [hres]
    exact mul_inv_cancel₀ h0
  exact (isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic _)).mp hunit

/-- The resultant of a polynomial with its derivative commutes with injective ring maps. -/
theorem resultant_derivative_map {K L : Type*} [CommRing K] [CommRing L] {φ : K →+* L}
    (hφ : Function.Injective φ) (P : K[X]) :
    (P.map φ).resultant (derivative (P.map φ)) = φ (P.resultant (derivative P)) := by
  rw [derivative_map, natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ,
    resultant_map_map]

/-- Over a field, a monic separable polynomial has nonzero resultant with its derivative. -/
theorem resultant_derivative_ne_zero {K : Type*} [Field K] {P : K[X]} (hm : P.Monic)
    (hP : P.Separable) : P.resultant (derivative P) ≠ 0 :=
  ((isUnit_resultant_iff_isCoprime hm).mpr hP).ne_zero

end Resultant

section GoodPlaces

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "GQ" => divisionRationalGroup D

/-- The point of `G_ℚ(ℚ_v)` with coordinates `1 ⊗ a ∈ (ℚ_v ⊗_ℚ A)ˣ`, for a unit `a` of `A`. -/
def divisionRationalLocalPoint (v : Place ℚ) : Aˣ →* PlaceGroupPoints ℚ GQ v :=
  (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v)).symm.toMonoidHom.comp
    (Units.map (Algebra.TensorProduct.includeRight :
      A →ₐ[ℚ] placeCompletion ℚ v ⊗[ℚ] A).toMonoidHom)

theorem affinePointsEquiv_divisionRationalLocalPoint (v : Place ℚ) (a : Aˣ) :
    FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v)
        (divisionRationalLocalPoint D v a) =
      Units.map (Algebra.TensorProduct.includeRight :
        A →ₐ[ℚ] placeCompletion ℚ v ⊗[ℚ] A).toMonoidHom a :=
  MulEquiv.apply_symm_apply _ _

theorem coe_affinePointsEquiv_divisionRationalLocalPoint (v : Place ℚ) (a : Aˣ) :
    (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v)
        (divisionRationalLocalPoint D v a) : placeCompletion ℚ v ⊗[ℚ] A) =
      (1 : placeCompletion ℚ v) ⊗ₜ[ℚ] (a : A) := by
  rw [affinePointsEquiv_divisionRationalLocalPoint]
  rfl

/-- The twisted norm of the point with coordinates `1 ⊗ a` is the point with coordinates
`1 ⊗ a σ(a)⁻¹`. -/
theorem divisionRationalLocalPoint_mul_localTwist (v : Place ℚ) (a : Aˣ) :
    divisionRationalLocalPoint D v a *
        divisionRationalLocalTwist D v (divisionRationalLocalPoint D v a) =
      divisionRationalLocalPoint D v (D.rationalInvolution.twistedNorm a) := by
  apply (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v)).injective
  have h : (D.rationalInvolution.baseChange (placeCompletion ℚ v)).inverseUnits
      (Units.map (Algebra.TensorProduct.includeRight :
        A →ₐ[ℚ] placeCompletion ℚ v ⊗[ℚ] A).toMonoidHom a) =
      Units.map (Algebra.TensorProduct.includeRight :
        A →ₐ[ℚ] placeCompletion ℚ v ⊗[ℚ] A).toMonoidHom (D.rationalInvolution.inverseUnits a) :=
    Units.ext rfl
  rw [map_mul, affinePointsEquiv_divisionRationalLocalTwist,
    affinePointsEquiv_divisionRationalLocalPoint, affinePointsEquiv_divisionRationalLocalPoint, h,
    AlgebraInvolution.twistedNorm, map_mul]

/-- The characteristic polynomial of the matrix coordinate at `w` of the point with coordinates
`1 ⊗ a` is the image of the reduced characteristic polynomial of `a`. -/
theorem charpoly_chartEquiv_divisionRationalLocalPoint [Algebra.IsCentral F A] [IsSimpleRing A]
    {q : Global.FinitePlace ℚ} (c : UnramifiedChart D.toSecondKindInvolution q n) (a : Aˣ)
    (w : FinitePlacesAbove F q) :
    (chartEquiv c.charts (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis
        (placeCompletion ℚ (.inr q)) (divisionRationalLocalPoint D (.inr q) a) :
          placeCompletion ℚ (.inr q) ⊗[ℚ] A) w).charpoly =
      (reducedCharpoly F A (a : A)).map (algebraMap F (w.1.adicCompletion F)) := by
  have hdim : reducedDegree F A = n := by
    change Nat.sqrt (Module.finrank F A) = n
    rw [D.dimension, pow_two, Nat.sqrt_eq]
  have h : chartEquiv c.charts (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis
      (placeCompletion ℚ (.inr q)) (divisionRationalLocalPoint D (.inr q) a) :
        placeCompletion ℚ (.inr q) ⊗[ℚ] A) w = c.charts w (1 ⊗ₜ[F] (a : A)) := by
    rw [affinePointsEquiv_divisionRationalLocalPoint]
    exact congrArg (c.charts w) ((PlaceTensor.placeTensorEquiv_tmul q A
      (1 : q.adicCompletion ℚ) (a : A) w).trans (by rw [map_one]))
  let e := (c.charts w).trans (Matrix.reindexAlgEquiv (w.1.adicCompletion F)
    (w.1.adicCompletion F) (finCongr hdim.symm))
  rw [h, reducedCharpoly_map_chart F A e]
  change _ = (Matrix.reindex (finCongr hdim.symm) (finCongr hdim.symm)
    (c.charts w (1 ⊗ₜ[F] (a : A)))).charpoly
  rw [Matrix.charpoly_reindex]

/-- **Rational points lie in the good levels at almost all places.** -/
theorem eventually_divisionRationalLocalPoint_mem_divisionGoodLevels (a : Aˣ) :
    ∀ᶠ q : Global.FinitePlace ℚ in cofinite,
      divisionRationalLocalPoint D (.inr q) a ∈ divisionGoodLevels D (.inr q) := by
  have hint (x : A) := eventually_all.2 fun i =>
    eventually_integralCoefficients (K := ℚ) ((divisionIntegralBasis F A).repr x i)
  filter_upwards [eventually_isDivisionGoodPlace D, hint (a : A), hint ((a⁻¹ : Aˣ) : A)]
    with q hq h₁ h₂
  rw [divisionGoodLevels_of_isDivisionGoodPlace D hq, mem_divisionRationalChartLevel_iff,
    Submonoid.mem_units_iff]
  have hc := divisionGoodChart_isIntegralIn D hq
  have hinv : (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ (.inr q))
      (divisionRationalLocalPoint D (.inr q) a))⁻¹ =
      FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ (.inr q))
        (divisionRationalLocalPoint D (.inr q) a⁻¹) := by
    rw [map_inv, map_inv]
  rw [hinv, Subring.mem_toSubmonoid, Subring.mem_toSubmonoid, mem_divisionChartOrder_iff D _ _ hc, mem_divisionChartOrder_iff D _ _ hc,
    coe_affinePointsEquiv_divisionRationalLocalPoint,
    coe_affinePointsEquiv_divisionRationalLocalPoint]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
    exact h₁ i
  · rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
    exact h₂ i

/-- Every finite place of `ℚ` is the place of a prime number. -/
theorem exists_eq_rationalPrimePlace (q : Global.FinitePlace ℚ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), q = rationalPrimePlace p :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv q).1, ⟨(Rat.HeightOneSpectrum.primesEquiv q).2⟩,
    (Equiv.symm_apply_apply _ q).symm⟩

/-- **The twisted coset condition at almost all places for rational points.** Let `a ∈ Aˣ`
whose twisted norm `a σ(a)⁻¹` has separable reduced characteristic polynomial over `F`. At all
but finitely many finite places `q` of `ℚ`, the point of `G_ℚ(ℚ_q)` with coordinates `1 ⊗ a`
lies in the good level and satisfies the twisted coset condition for it: every `x` with
`x⁻¹ y θ(x)` in the level is `c k` with `c` in the twisted centralizer of `y` and `k` in the
level. -/
theorem eventually_isTwistedCosetCondition_divisionGoodLevels
    [Algebra.IsCentral F A] [IsSimpleRing A] (a : Aˣ)
    (hreg : (reducedCharpoly F A ((D.rationalInvolution.twistedNorm a : Aˣ) : A)).Separable) :
    ∀ᶠ q : Global.FinitePlace ℚ in cofinite,
      divisionRationalLocalPoint D (.inr q) a ∈ divisionGoodLevels D (.inr q) ∧
        IsTwistedCosetCondition (divisionRationalLocalTwist D (.inr q))
          (divisionRationalLocalPoint D (.inr q) a)
          (divisionGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ GQ (.inr q))) := by
  set N : A := ((D.rationalInvolution.twistedNorm a : Aˣ) : A)
  set r := (reducedCharpoly F A N).resultant (derivative (reducedCharpoly F A N))
  have hr0 : r ≠ 0 := resultant_derivative_ne_zero (reducedCharpoly_monic F A N) hreg
  have hr := eventually_all_placesAbove (eventually_integralCoefficients r⁻¹)
  filter_upwards [eventually_isDivisionGoodPlace D,
    eventually_divisionRationalLocalPoint_mem_divisionGoodLevels D a, hr] with q hq hmem hrq
  refine ⟨hmem, ?_⟩
  obtain ⟨p, _, rfl⟩ := exists_eq_rationalPrimePlace q
  set c := divisionGoodChart D hq
  rw [divisionGoodLevels_of_isDivisionGoodPlace D hq] at hmem ⊢
  set y := divisionRationalLocalPoint D (.inr (rationalPrimePlace p)) a
  have hδ : divisionRationalChartUnits D c y ∈ linearLevel F n p :=
    (mem_divisionRationalChartLevel_iff_linearLevel D c y).mp hmem
  refine isTwistedCosetCondition_divisionRationalChartLevel D c hq.1 ⟨hδ, fun w => ?_⟩
  have hN : twistedNorm c (divisionRationalChartUnits D c y) =
      divisionRationalChartUnits D c
        (divisionRationalLocalPoint D (.inr (rationalPrimePlace p))
          (D.rationalInvolution.twistedNorm a)) := by
    rw [twistedNorm, ← divisionRationalChartUnits_localTwist, ← map_mul,
      divisionRationalLocalPoint_mul_localTwist]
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
        (divisionRationalLocalPoint D (.inr (rationalPrimePlace p))
          (D.rationalInvolution.twistedNorm a)) :
            placeCompletion ℚ (.inr (rationalPrimePlace p)) ⊗[ℚ] A) w).charpoly.resultant
        (derivative (chartEquiv c.charts (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis
          (placeCompletion ℚ (.inr (rationalPrimePlace p)))
          (divisionRationalLocalPoint D (.inr (rationalPrimePlace p))
            (D.rationalInvolution.twistedNorm a)) :
              placeCompletion ℚ (.inr (rationalPrimePlace p)) ⊗[ℚ] A) w).charpoly) = _
    rw [charpoly_chartEquiv_divisionRationalLocalPoint D c _ w,
      resultant_derivative_map (algebraMap F (w.1.adicCompletion F)).injective]
  apply separable_charpoly_integralMatrixOf
  · rw [hres]
    exact (_root_.map_ne_zero _).mpr hr0
  · rw [hres, ← map_inv₀]
    exact hrq w

end GoodPlaces

end Langlands.Shimura.HarrisClozel
