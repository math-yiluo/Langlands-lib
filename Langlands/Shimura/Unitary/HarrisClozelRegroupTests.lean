import Langlands.Shimura.Unitary.HarrisClozelFiniteCoordinates
import Langlands.Shimura.Unitary.HarrisClozelRealCoordinates
import Langlands.Global.ArithmeticExceptionalSets

/-! # Regrouping division tests over the rational places -/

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
open scoped CompactlySupported TensorProduct

namespace Langlands.Shimura.HarrisClozel
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution
open scoped CategoryTheory.MonObj
open Langlands.Global.AdelicFunctoriality
open scoped NumberField PlaceFactor
open Classical

/-- Multiplication over the full preimage of a finite set of primes. -/
theorem prod_exceptionalPreimage {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (t : Finset (Global.FinitePlace K))
    (f : Global.FinitePlace L → ℂ) :
    (∏ q ∈ t, ∏ w : FinitePlacesAbove L q, f w.1) =
      ∏ w ∈ numberFieldExceptionalPreimage t, f w := by
  have h : ∀ w ∈ numberFieldExceptionalPreimage (L := L) t, w.under (𝓞 K) ∈ t :=
    fun w => (mem_numberFieldExceptionalPreimage t w).mp
  refine Eq.trans ?_ (Finset.prod_fiberwise_of_maps_to h f)
  refine Finset.prod_congr rfl fun q hq => ?_
  refine Finset.prod_bij (fun w _ => w.1) (fun w _ => ?_)
    (fun _ _ _ _ e => Subtype.ext e) (fun w hw => ?_) (fun _ _ => rfl)
  · simp only [Finset.mem_filter, mem_numberFieldExceptionalPreimage, finitePlacesAbove_under q w,
      hq, and_self]
  · have e := (Finset.mem_filter.mp hw).2
    subst q
    exact ⟨⟨w, liesOver_under w⟩, Finset.mem_univ _, rfl⟩

variable (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

/-- The CM places over a finite set of rational primes, together with all infinite places. -/
def divisionTestPlaces (t : Finset (Global.FinitePlace ℚ)) : Finset (Place F) :=
  Finset.univ.disjSum (numberFieldExceptionalPreimage (L := F)
    (numberFieldExceptionalPreimage (L := E) t))

@[simp] theorem inr_mem_divisionTestPlaces (t : Finset (Global.FinitePlace ℚ))
    (w : Global.FinitePlace F) :
    (Sum.inr w : Place F) ∈ divisionTestPlaces E F t ↔ (w.under (𝓞 E)).under (𝓞 ℚ) ∈ t := by
  simp [divisionTestPlaces]

@[simp] theorem inl_mem_divisionTestPlaces (t : Finset (Global.FinitePlace ℚ))
    (w : NumberField.InfinitePlace F) :
    (Sum.inl w : Place F) ∈ divisionTestPlaces E F t := by
  simp [divisionTestPlaces]

variable {E F} [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F]
  {A : Type}
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
set_option hygiene false in
local notation "Gd" => divisionGroup (E := F) (A := A)
set_option hygiene false in
local notation "AG" => AdelicGroupPoints F Gd
set_option hygiene false in
local notation "GQ" => divisionRationalGroup D
variable [FiniteDimensional E A]
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {r : ℕ} (s : Fin r ≃ (E →+* ℝ))
  {m : Global.FinitePlace ℚ → ℕ} (σ : ∀ q, Fin (m q) ≃ FinitePlacesAbove E q)
  (φ : ∀ w, PlaceGroupPoints F Gd w → ℂ)

/-- The rational local test formed from the local tests over the CM field. -/
def regroupDivisionTest : ∀ j, PlaceGroupPoints ℚ GQ j → ℂ
  | .inl v => by
    have h : v = Rat.infinitePlace := Subsingleton.elim _ _
    subst v
    exact fun y => ∏ i, φ (.inl (NumberField.InfinitePlace.mk (Φ (s i))))
      ((signaturePlaceChart D C (s i)).symm (realFactorsFinEquiv D C s y i))
  | .inr q => fun y => ∏ i, finiteDivisionProduct (σ q i).1 (fun w => φ (.inr w))
      (placeFactorsFinEquiv D q (σ q) y i)

theorem prod_regroupDivisionTest (hΦ : IsCMSection E F Φ)
    (t : Finset (Global.FinitePlace ℚ)) (x : AG) :
    (∏ j ∈ Finset.univ.disjSum t, regroupDivisionTest D C s σ φ j
      (atPlace ℚ GQ j (divisionRationalAdelicEquiv D x))) =
      ∏ w ∈ divisionTestPlaces E F t, φ w (atPlace F Gd w x) := by
  unfold divisionTestPlaces
  rw [Finset.prod_disjSum, Finset.prod_disjSum]
  congr 1
  · rw [Fintype.prod_eq_single Rat.infinitePlace (fun _ hv => (hv (Subsingleton.elim _ _)).elim)]
    exact realDivisionProduct_atPlace D C hΦ s (fun v => φ (.inl v)) x
  · rw [← prod_exceptionalPreimage, ← prod_exceptionalPreimage]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [regroupDivisionTest]
    refine Fintype.prod_equiv (σ q) _ _ fun i => ?_
    exact finiteDivisionProduct_atPlace D (fun w => φ (.inr w)) q (σ q i) x

variable (t : Finset (Global.FinitePlace ℚ))
  (U : ∀ w, Subgroup (PlaceGroupPoints F Gd w)) (V : ∀ j, Subgroup (PlaceGroupPoints ℚ GQ j))

/-- Compatibility of the unselected levels prime by prime, tested on division
adeles. At each prime all CM components must belong to their respective levels. -/
def HasCompatibleDivisionLevels : Prop :=
  ∀ q ∉ t, ∀ x : AG, atPlace ℚ GQ (.inr q) (divisionRationalAdelicEquiv D x) ∈ V (.inr q) ↔
    ∀ v : FinitePlacesAbove E q, ∀ w : FinitePlacesAbove F v.1,
      atPlace F Gd (.inr w.1) x ∈ U (.inr w.1)

omit [Algebra.IsCentral F A] [FiniteDimensional E A] in
theorem HasCompatibleDivisionLevels.away (h : HasCompatibleDivisionLevels D t U V) (x : AG) :
    (∀ j ∉ Finset.univ.disjSum t, atPlace ℚ GQ j (divisionRationalAdelicEquiv D x) ∈ V j) ↔
      ∀ w ∉ divisionTestPlaces E F t, atPlace F Gd w x ∈ U w := by
  constructor
  · intro hx w hw
    cases w with
    | inl v => exact (hw (inl_mem_divisionTestPlaces E F t v)).elim
    | inr w =>
      let u := w.under (𝓞 E)
      let q := u.under (𝓞 ℚ)
      have hq : q ∉ t := fun ht => hw ((inr_mem_divisionTestPlaces E F t w).mpr ht)
      exact (h q hq x).mp (hx (.inr q) (fun hj => hq (Finset.inr_mem_disjSum.mp hj)))
        ⟨u, liesOver_under u⟩ ⟨w, liesOver_under w⟩
  · intro hx j hj
    cases j with
    | inl v => exact (hj (Finset.inl_mem_disjSum.mpr (Finset.mem_univ _))).elim
    | inr q =>
      have hq : q ∉ t := fun ht => hj (Finset.inr_mem_disjSum.mpr ht)
      refine (h q hq x).mpr fun v w => hx (.inr w.1) ?_
      rw [inr_mem_divisionTestPlaces, finitePlacesAbove_under v.1 w, finitePlacesAbove_under q v]
      exact hq

/-- Equivalence of the two restricted product descriptions, including the
indicators of the levels outside the finite set. -/
theorem isAdelicFactorization_regroupDivisionTest_iff (hΦ : IsCMSection E F Φ)
    (h : HasCompatibleDivisionLevels D t U V) (f : AG → ℂ) :
    IsAdelicFactorization ℚ (Finset.univ.disjSum t) (regroupDivisionTest D C s σ φ) V
        (f ∘ (divisionRationalAdelicEquiv D).symm) ↔
      IsAdelicFactorization F (divisionTestPlaces E F t) φ U f := by
  unfold IsAdelicFactorization
  rw [(divisionRationalAdelicEquiv D).surjective.forall]
  refine forall_congr' fun x => ?_
  simp only [Function.comp_apply, ContinuousMulEquiv.symm_apply_apply, Set.indicator,
    Set.mem_ofPred_eq, HasCompatibleDivisionLevels.away D t U V h,
    prod_regroupDivisionTest D C s σ φ hΦ t]

end Langlands.Shimura.HarrisClozel
