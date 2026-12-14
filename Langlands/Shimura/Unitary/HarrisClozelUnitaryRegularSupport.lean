import Langlands.Shimura.Unitary.HarrisClozelFibreWeightAssembly
import Langlands.Shimura.Unitary.HarrisClozelSplitPlaceMatching
import Langlands.Shimura.Unitary.HarrisClozelPlaceChartRegularity
import Langlands.Shimura.Unitary.HarrisClozelTraceComparison
import Langlands.TraceFormula.AdelicFactorizationGeometry

/-! # Regularity of unitary contributions from a split division factor -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2400000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
namespace Langlands.Shimura.HarrisClozel
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution
open scoped CategoryTheory.MonObj TensorProduct

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (hG₀ : D.rationalUnitaryGroupScheme.IsConnectedReductive)
set_option hygiene false in
local notation "Gd" => divisionGroup (E := F) (A := A)
set_option hygiene false in
local notation "G₀" => D.rationalUnitaryGroupScheme
set_option hygiene false in
local notation "N₀" => normOneSubgroup ℚ G₀
set_option hygiene false in
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀
set_option hygiene false in
local notation "H₀" => AdelicGroupPoints ℚ G₀

open Langlands.Global.AdelicFunctoriality Langlands.Shimura.KottwitzLocal Langlands.HarmonicAnalysis
open scoped PlaceFactor

section General
variable [FiniteDimensional E A] [IsCMField F] (q : Langlands.Global.FinitePlace ℚ) {m : ℕ}
  (σ : Fin m ≃ FinitePlacesAbove E q) (i : Fin m)
  (p : Langlands.Global.FinitePlace F) [hp : p.asIdeal.LiesOver (σ i).1.asIdeal]
  (hs : FiniteUnitary.IsSplitPlace E F (σ i).1)
  {Δ : Type} [Ring Δ] [IsSimpleRing Δ] [Algebra (FiniteCompletion F p) Δ]
  [FiniteDimensional (FiniteCompletion F p) Δ] [Algebra.IsCentral (FiniteCompletion F p) Δ]
  (t : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ)

local notation "Kp" => FiniteCompletion F p
local notation "chart" => (finiteAlgebraPlaceUnitEquiv F A p).trans
  (Units.mapEquiv t.toRingEquiv.toMulEquiv)

/-- The projection of the unitary group at a rational prime onto the unit group of the completion
at a chosen place over a split factor. -/
def splitUnitaryProjection : PlaceGroupPoints ℚ G₀ (.inr q) →* Δˣ where
  toFun x := chart ((splitUnitaryFactorEquiv D (σ i).1 p hs).symm
    (placeFactorsUnitaryEquiv D q σ x i))
  map_one' := by simp
  map_mul' x y := by simp

omit [IsSimpleRing Δ] [FiniteDimensional Kp Δ] [Algebra.IsCentral Kp Δ] in
include hG₀ in
/-- The projected principal point is the usual localization of the underlying division unit. -/
theorem splitUnitaryProjection_principal (z : Γ₀) :
    splitUnitaryProjection D q σ i p hs t (atPlace ℚ G₀ (.inr q) ((z : N₀) : H₀)) =
      chart (atPlace F Gd (.inr p) (rational F Gd ((divisionRationalUnitsEquiv A).symm
        ((rationalNormOneEquiv D z).val : Aˣ)))) := by
  let a := (rationalNormOneEquiv D z).val
  let x := atPlace ℚ G₀ (.inr q) ((z : N₀) : H₀)
  have h : (placeFactorsUnitaryEquiv D q σ x i).val = placeFactorPoint (σ i).1 a := by
    dsimp only [x, a]
    rw [placeFactorsUnitaryEquiv_apply, ← atPlace_map_unitaryDivisionInclusion,
      map_rationalNormOne_eq_divisionRationalAdelicPoint D hG₀,
      atPlace_divisionRationalAdelicPoint, placeFactorsFinEquiv_point]
  let y := (splitFactorContinuousEquiv (σ i).1 p hs (placeFactorPoint (σ i).1 a)).1
  have hy : (splitUnitaryFactorEquiv D (σ i).1 p hs).symm
      (placeFactorsUnitaryEquiv D q σ x i) = y := by
    apply (splitUnitaryFactorEquiv D (σ i).1 p hs).injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [h, splitUnitaryFactorEquiv_apply]
    exact (splitFactorContinuousEquiv_point D (σ i).1 p hs (rationalNormOneEquiv D z).prop).symm
  change chart ((splitUnitaryFactorEquiv D (σ i).1 p hs).symm
    (placeFactorsUnitaryEquiv D q σ x i)) = _
  rw [hy]
  apply congrArg (Units.mapEquiv t.toRingEquiv.toMulEquiv)
  apply Units.ext
  change (finiteAlgebraPlaceUnitEquiv F A p y : Kp ⊗[F] A) =
    (finiteAlgebraPlaceUnitEquiv F A p (atPlace F Gd (.inr p) (rational F Gd
      ((divisionRationalUnitsEquiv A).symm a))) : Kp ⊗[F] A)
  rw [finiteAlgebraPlaceUnitEquiv_rational]
  have he : divisionRationalUnitsEquiv (F := F) A ((divisionRationalUnitsEquiv (F := F) A).symm a) = a :=
    MulEquiv.apply_symm_apply _ _
  change (finiteAlgebraPlaceUnitEquiv F A p y : Kp ⊗[F] A) =
    1 ⊗ₜ[F] (divisionRationalUnitsEquiv (F := F) A
      ((divisionRationalUnitsEquiv (F := F) A).symm a) : A)
  rw [he]
  exact splitFactorPoint_chart_val (σ i).1 p hs a

/-- If the retained rational factor has regular projected support then every contributing
unitary point is regular. -/
theorem isRegular_of_splitUnitarySupport {T : Finset (Place ℚ)} (hq : (.inr q : Place ℚ) ∈ T)
    (fT : ∀ j, PlaceGroupPoints ℚ G₀ j → ℂ) (U : ∀ j, Subgroup (PlaceGroupPoints ℚ G₀ j))
    (f : H₀ → ℂ) (hf : IsAdelicFactorization ℚ T fT U f)
    (hr : ∀ y, fT (.inr q) y ≠ 0 → IsRegularCompletionUnit Kp Δ (splitUnitaryProjection D q σ i p hs t y))
    (z : Γ₀) (hz : IsUnitaryContributingPoint D hG₀ f z) :
    IsRegular F A ((rationalNormOneEquiv D z).val : Aˣ) := by
  obtain ⟨x, hx⟩ := hz
  rw [canonicalNormOneAverage_unitary D (isDivision_of_divisionRing D) hG₀] at hx
  obtain ⟨outside, hout, _⟩ := hf.exists_exterior ℚ G₀ hq
  rw [hout] at hx
  have h := hr _ (left_ne_zero_of_mul (right_ne_zero_of_mul hx))
  simp only [twistedConj_apply, MonoidHom.id_apply, Subgroup.coe_mul, Subgroup.coe_inv,
    _root_.map_mul, _root_.map_inv] at h
  rw [splitUnitaryProjection_principal D hG₀ q σ i p hs t z] at h
  let c := splitUnitaryProjection D q σ i p hs t (atPlace ℚ G₀ (.inr q) (x : H₀))
  have hc := h.conjugate c⁻¹
  simp only [c, inv_inv, mul_inv_cancel_left, mul_assoc, mul_inv_cancel, mul_one] at hc
  have hglobal := isRegular_of_isRegular_atPlace_rational p t _ hc
  rwa [MulEquiv.apply_symm_apply] at hglobal
end General

variable [FiniteDimensional E A] [IsCMField F] (q : Langlands.Global.FinitePlace ℚ) {m : ℕ}
  (σ : Fin m ≃ FinitePlacesAbove E q) (i : Fin m)
  (p : Langlands.Global.FinitePlace F) [hp : p.asIdeal.LiesOver (σ i).1.asIdeal]
  (hs : FiniteUnitary.IsSplitPlace E F (σ i).1)
  {Δ : Type} [DivisionRing Δ] [Algebra (FiniteCompletion F p) Δ]
  [FiniteDimensional (FiniteCompletion F p) Δ] [Algebra.IsCentral (FiniteCompletion F p) Δ]
  (t : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ)

local notation "Kp" => FiniteCompletion F p
local notation "chart" => (finiteAlgebraPlaceUnitEquiv F A p).trans
  (Units.mapEquiv t.toRingEquiv.toMulEquiv)

variable [TopologicalSpace Δ] [IsTopologicalGroup Δˣ] [T2Space Δˣ] [LocallyCompactSpace Δˣ]
  [TotallyDisconnectedSpace Δˣ]

private local instance : MeasurableSpace Δˣ := borel _
private local instance : BorelSpace Δˣ := ⟨rfl⟩

/-- The two regularity hypotheses of the trace comparison for an exceptional split
pair and its convolution. Other places above the rational prime may contribute an
arbitrary extra factor `b`. -/
theorem SplitDivisionExceptionalTests.regularSupport_pair
    (μD : Measure Δˣ) [μD.IsHaarMeasure] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Δˣ V) (hρ : IsAdmissible ρ)
    (test : SplitDivisionExceptionalTests Kp Δ μD ρ hρ)
    {S : Finset (Place F)} (hpS : (.inr p : Place F) ∈ S)
    (hcS : (.inr (conjFinitePlace E p) : Place F) ∈ S)
    (φS : ∀ j, PlaceGroupPoints F Gd j → ℂ) (U : ∀ j, Subgroup (PlaceGroupPoints F Gd j))
    (φ : AdelicGroupPoints F Gd → ℂ) (hφ : IsAdelicFactorization F S φS U φ)
    (h₀ : ∀ x, φS (.inr p) x = test.factors 0 (chart x))
    (h₁ : ∀ y, φS (.inr (conjFinitePlace E p)) y =
      test.factors 1 (chart (divisionLocalInvolution D p y)))
    {T : Finset (Place ℚ)} (hq : (.inr q : Place ℚ) ∈ T)
    (fT : ∀ j, PlaceGroupPoints ℚ G₀ j → ℂ) (W : ∀ j, Subgroup (PlaceGroupPoints ℚ G₀ j))
    (f : H₀ → ℂ) (hf : IsAdelicFactorization ℚ T fT W f)
    (b : PlaceGroupPoints ℚ G₀ (.inr q) → ℂ)
    (hb : ∀ y, fT (.inr q) y = convolutionProduct μD test.factors
      (splitUnitaryProjection D q σ i p hs t y) * b y) :
    HasRegularTwistedNormSupport D p t φ ∧
      ∀ z : Γ₀, IsUnitaryContributingPoint D hG₀ f z →
        IsRegular F A ((rationalNormOneEquiv D z).val : Aˣ) := by
  constructor
  · apply test.hasRegularTwistedNormSupport D p t μD ρ hρ φ
    intro y hy
    obtain ⟨_, hleft, _⟩ := hφ.exists_exterior F Gd hpS
    obtain ⟨_, hright, _⟩ := hφ.exists_exterior F Gd hcS
    apply mul_ne_zero
    · rw [hleft, h₀] at hy
      exact left_ne_zero_of_mul hy
    · rw [hright, h₁] at hy
      exact left_ne_zero_of_mul hy
  · apply isRegular_of_splitUnitarySupport D hG₀ q σ i p hs t hq fT W f hf
    intro y hy
    rw [hb] at hy
    exact test.regularSupport (left_ne_zero_of_mul hy)

end Langlands.Shimura.HarrisClozel
