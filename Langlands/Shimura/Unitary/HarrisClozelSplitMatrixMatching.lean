import Langlands.Shimura.Unitary.HarrisClozelSphericalRegularTests
import Langlands.Shimura.Unitary.HarrisClozelSplitRegularSupport
import Langlands.Shimura.Unitary.HarrisClozelSplitFunctions
import Langlands.TraceFormula.DivisionLocalOccurrenceSupport
import Langlands.Global.FiniteAdelicGL.PadicComparison

/-! # Matching regular spherical tests in an auxiliary split chart -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000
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
set_option hygiene false in
local notation "Gd" => divisionGroup (E := F) (A := A)
open Langlands.Global.AdelicFunctoriality Langlands.Shimura.KottwitzLocal Langlands.HarmonicAnalysis
open scoped PlaceFactor
variable [FiniteDimensional E A] [IsCMField F] (q : Langlands.Global.FinitePlace ℚ)
  (v : FinitePlacesAbove E q) (p : Langlands.Global.FinitePlace F)
  [hp : p.asIdeal.LiesOver v.1.asIdeal] (hs : FiniteUnitary.IsSplitPlace E F v.1)
  {r : ℕ} (t : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p]
    Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p))

open Langlands.Unramified Langlands.Correspondence FiniteUnitary
local notation "P" => CompletionPadic.padicField p
local notation "H" => GeneralLinear (r + 1) (P).Carrier
local notation "Gp" => PlaceGroupPoints F Gd (.inr p)

private def canonicalTarget {X Y : Type} [TopologicalSpace X] [T : TopologicalSpace Y]
    [Mul X] [Mul Y] (a : X ≃ₜ* Y) (U : TopologicalSpace Y) (h : T = U) :
    @ContinuousMulEquiv X _ Y U _ _ where
  toMulEquiv := @ContinuousMulEquiv.toMulEquiv X _ Y T _ _ a
  continuous_toFun := by subst U; exact a.continuous
  continuous_invFun := by subst U; exact a.symm.continuous

/-- The completed matrix chart with the canonical p-adic topology of the local test. -/
def splitMatrixPadicChart : @ContinuousMulEquiv Gp _ H
    ((P).canonicalGeneralLinearTopology (r + 1)) _ _ :=
  canonicalTarget (splitLocalChartContinuousEquiv F A p r t) _
    (FiniteAdelicGL.localGL_topology_eq F p (r + 1))

private local instance : TopologicalSpace H := (P).canonicalGeneralLinearTopology (r + 1)
private local instance : IsTopologicalGroup H := (P).canonicalGeneralLinearTopologicalGroup (r + 1)
private local instance : MeasurableSpace H := borel _
private local instance : BorelSpace H := ⟨rfl⟩
private local instance : (sphericalHaar P r).IsHaarMeasure := sphericalHaar_isHaar P r

local notation "e" => splitMatrixPadicChart p t
local notation "m" => sphericalHaar P r

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear (r + 1) (CompletionPadic.padicField p).Carrier) V) (hρ : IsAdmissible ρ)

/-- Fixed measures match the pairs for every representation and every test in this chart. -/
theorem exists_split_matrix_matching_measures :
    ∃ (mD : Measure (v.1.adicCompletion E ⊗[E] A)ˣ)
      (mU : Measure (D.involution.baseChange (v.1.adicCompletion E)).unitary),
    mD.IsHaarMeasure ∧ mU.IsHaarMeasure ∧ ∀ b : Fin 2 → SchwartzBruhat H,
    IsMatchingFactor D v.1 mD mU (splitDivisionFunctions D p e b)
      (splitUnitaryFunction D v.1 p hs e m b) :=
  exists_split_matching_measures D v.1 p hs e m


omit [FiniteDimensional E A] in
/-- The auxiliary tests impose regularity on any families with these entries over `v`. -/
theorem hasSplitRegularSupport_of_matrixTests (test : SplitMatrixTests P ρ hρ)
    (φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ)
    (f : ∀ u : Global.FinitePlace E, (D.involution.baseChange (u.adicCompletion E)).unitary → ℂ)
    (hφ : ∀ w : FinitePlacesAbove F v.1, φ w.1 = splitDivisionFunctions D p e test.factors w.1)
    (hf : f v.1 = splitUnitaryFunction D v.1 p hs e m test.factors) :
    HasSplitRegularSupport D q v p hs t φ f := by
  obtain ⟨h₀, h₁⟩ := splitDivisionFunctions_apply D v.1 p hs e test.factors
  constructor
  · intro x y hxy
    have hc := (splitPlaceConjugatePair E F v.1 hs p hp).2.1
    have h₀' := (hφ ⟨p, hp⟩).trans h₀
    have h₁' := (hφ ⟨conjFinitePlace E p, hc⟩).trans h₁
    change φ p = _ at h₀'
    change φ (conjFinitePlace E p) = _ at h₁'
    rw [h₀', h₁'] at hxy
    rw [_root_.map_mul]
    exact test.productRegularSupport _ _ hxy
  · intro y hy
    rw [hf] at hy
    exact test.regularSupport _ hy

end Langlands.Shimura.HarrisClozel
