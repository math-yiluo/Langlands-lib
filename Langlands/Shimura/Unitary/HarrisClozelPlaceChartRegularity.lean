import Langlands.Shimura.Unitary.HarrisClozelRegularFibreSupport
import Langlands.Shimura.Unitary.HarrisClozelDivisionExceptionalTests
import Langlands.Algebra.ReducedNormScalarExtension

/-! # Regular twisted norms at a split place pair and at a complex place

At a finite place `p` of the CM field `F`, the component at `p` of the twisted norm `y θ(y)` of an
adelic point of the Harris division group is `y_p θ_p(y_{c(p)})`, where `c(p)` is the conjugate
place and `θ_p` the local component of the involution. A test whose factors at `p` and `c(p)` have
regular product support, such as the split exceptional tests, therefore has regular local twisted
norm support at `p`.

At a complex place `v`, a chart `e` of the group of points at `v` onto `GL_n(ℂ)` that carries the
local involution to `y ↦ τ(y)⁻¹` carries the component at `v` of `y θ(y)` to the twisted norm
`g τ(g)⁻¹` of `g = e(y_v)`. When the chart computes reduced characteristic polynomials of rational
points along an embedding `F → ℂ`, every rational point of the twisted norm fibre of a unit with
regular twisted norm has regular twisted norm at `v`. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.TraceFormula

namespace Langlands.Shimura.HarrisClozel

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.Shimura.AlgebraInvolution Langlands.Shimura.ClozelRealPlace
open scoped CategoryTheory.MonObj TensorProduct

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "AG" => AdelicGroupPoints F Gd
local notation "Nd" => normOneSubgroup F Gd
local notation "Γ" => rationalNormOneSubgroup F Gd
local notation "s" => D.involution.baseChange (Adeles E)
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)

section SplitPair

variable (p : Langlands.Global.FinitePlace F)

omit [Algebra.IsCentral F A] in
/-- The component at a finite place `p` of the twisted norm `y θ(y)` is the component of `y` at
`p` times the local involution `θ_p` of the component of `y` at the conjugate place `c(p)`. -/
theorem atPlace_mul_divisionAdelicInvolution_finite (y : AG) :
    atPlace F Gd (.inr p) (y * divisionAdelicInvolution D y) =
      atPlace F Gd (.inr p) y *
        divisionLocalInvolution D p (atPlace F Gd (.inr (conjFinitePlace E p)) y) := by
  rw [_root_.map_mul, atPlace_divisionAdelicInvolution_finite]

variable {Δ : Type} [DivisionRing Δ]
  [Algebra (FiniteCompletion F p) Δ] [FiniteDimensional (FiniteCompletion F p) Δ]
  [Algebra.IsCentral (FiniteCompletion F p) Δ]
  (t : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ)

local notation "Kp" => FiniteCompletion F p
local notation "chart" => (finiteAlgebraPlaceUnitEquiv F A p).trans
  (Units.mapEquiv t.toRingEquiv.toMulEquiv)

omit [Algebra.IsCentral F A] in
/-- **Regular support from a product test at `p` and `c(p)`.** Let `φ₀, φ₁` be functions on
`Δˣ` with `x y` regular whenever `φ₀(x) φ₁(y) ≠ 0`. If `f(y) ≠ 0` forces
`φ₀(y_p) φ₁(θ_p(y_{c(p)})) ≠ 0` through the chart at `p`, then `f` has regular local twisted
norm support at `p`. -/
theorem hasRegularTwistedNormSupport_of_productRegularSupport (φ₀ φ₁ : Δˣ → ℂ)
    (hφ : ∀ x y, φ₀ x * φ₁ y ≠ 0 → JacquetLanglands.IsRegular Kp Δ (x * y))
    (f : AG → ℂ)
    (hf : ∀ y, f y ≠ 0 → φ₀ (chart (atPlace F Gd (.inr p) y)) *
      φ₁ (chart (divisionLocalInvolution D p (atPlace F Gd (.inr (conjFinitePlace E p)) y))) ≠ 0) :
    HasRegularTwistedNormSupport D p t f := by
  intro y hy
  rw [atPlace_mul_divisionAdelicInvolution_finite, _root_.map_mul]
  exact hφ _ _ (hf y hy)

section Exceptional

variable [TopologicalSpace Δ] [IsTopologicalGroup Δˣ] [T2Space Δˣ] [LocallyCompactSpace Δˣ]
  [TotallyDisconnectedSpace Δˣ]

private local instance placeUnitsMeasurableSpace : MeasurableSpace Δˣ := borel _
private local instance placeUnitsBorelSpace : BorelSpace Δˣ := ⟨rfl⟩

omit [Algebra.IsCentral F A] in
/-- **Split exceptional tests.** If `f(y) ≠ 0` forces the two factors of a split exceptional test
in `Δ` not to vanish at `y_p` and `θ_p(y_{c(p)})`, then `f` has regular local twisted norm
support at `p`. -/
theorem SplitDivisionExceptionalTests.hasRegularTwistedNormSupport
    (m : Measure Δˣ) [m.IsHaarMeasure] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Δˣ V) (hρ : IsAdmissible ρ)
    (test : SplitDivisionExceptionalTests (FiniteCompletion F p) Δ m ρ hρ) (f : AG → ℂ)
    (hf : ∀ y, f y ≠ 0 → test.factors 0 (chart (atPlace F Gd (.inr p) y)) *
      test.factors 1 (chart (divisionLocalInvolution D p
        (atPlace F Gd (.inr (conjFinitePlace E p)) y))) ≠ 0) :
    HasRegularTwistedNormSupport D p t f :=
  hasRegularTwistedNormSupport_of_productRegularSupport D p t (test.factors 0) (test.factors 1)
    test.productRegularSupport f hf

end Exceptional

end SplitPair

section ComplexPlace

variable (v : NumberField.InfinitePlace F)
  (e : PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inl v) ≃ₜ* ComplexGroup n)

/-- **Algebra charts at a complex place.** The chart `e` of the group of points at `v` onto
`GL_n(ℂ)` computes reduced characteristic polynomials of rational points: for some embedding
`φ : F → ℂ`, the characteristic polynomial of the chart image of the component at `v` of a
rational point is the reduced characteristic polynomial of its unit in `A`, mapped along `φ`. -/
def IsAlgebraPlaceChart : Prop :=
  ∃ φ : F →+* ℂ, ∀ q : RationalGroupPoints F (divisionGroup (E := F) (A := A)),
    (matrixOf (e (atPlace F (divisionGroup (E := F) (A := A)) (.inl v)
      (rational F (divisionGroup (E := F) (A := A)) q)))).charpoly =
      (CentralSimple.reducedCharpoly F A (divisionRationalUnitsEquiv A q : A)).map φ

omit [IsTotallyComplex F] in
/-- A chart that agrees on rational points with an `ℂ`-algebra isomorphism
`ℂ ⊗[F] A ≃ M_n(ℂ)` is an algebra chart. -/
theorem isAlgebraPlaceChart_of_matrixChart [Algebra F ℂ]
    (u : ℂ ⊗[F] A ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (hu : ∀ q : RationalGroupPoints F Gd,
      matrixOf (e (atPlace F Gd (.inl v) (rational F Gd q))) =
        u (1 ⊗ₜ[F] (divisionRationalUnitsEquiv A q : A))) :
    IsAlgebraPlaceChart v e :=
  ⟨algebraMap F ℂ, fun q => by
    let A₀ : CSA F := { toAlgCat := AlgCat.of F A }
    rw [hu]
    exact (CentralSimple.reducedCharpoly_map_chart_fintype A₀ u
      (divisionRationalUnitsEquiv A q : A)).symm⟩

variable {v e} {τ : AlgebraInvolution ℝ (MatrixAlgebra n)}

omit [Algebra.IsCentral F A] in
/-- Through a chart carrying the local involution to `y ↦ τ(y)⁻¹`, the twisted norm of the
component at `v` of `y` is the component at `v` of the twisted norm `y θ(y)`. -/
theorem twistedNorm_chart_atPlace (he : IsDivisionPlaceChart D v e τ) (y : AG) :
    τ.twistedNorm (e (atPlace F Gd (.inl v) y)) =
      e (atPlace F Gd (.inl v) (y * divisionAdelicInvolution D y)) := by
  rw [_root_.map_mul, _root_.map_mul, atPlace_divisionAdelicInvolution_real, he]
  rfl

/-- **Regularity at a complex place on a regular fibre.** Let `e` be an algebra chart at `v`
carrying the local involution to `y ↦ τ(y)⁻¹`. Every rational norm-one point in the twisted norm
fibre of a unit `δ` with regular twisted norm has, through `e`, regular twisted norm at `v`. -/
theorem isRegular_twistedNorm_chart_of_mem_fibre (he : IsDivisionPlaceChart D v e τ)
    (hchart : IsAlgebraPlaceChart v e) (δ : Aˣ)
    (hδ : JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ)) (x : Nd) (hx : x ∈ Γ)
    (hfib : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ)) :
    ClozelRealPlace.IsRegular (τ.twistedNorm (e (atPlace F Gd (.inl v) x.val))) := by
  obtain ⟨q, rfl⟩ := hx
  have hN := (rationalNormOne_mem_fibre_iff D δ q).mp hfib
  obtain ⟨φ, hφ⟩ := hchart
  rw [twistedNorm_chart_atPlace D he, rationalNormOne_val, rational_mul_divisionAdelicInvolution D q]
  unfold ClozelRealPlace.IsRegular
  rw [hφ, MulEquiv.apply_symm_apply, hN]
  exact Polynomial.Separable.map hδ

end ComplexPlace

end Langlands.Shimura.HarrisClozel
