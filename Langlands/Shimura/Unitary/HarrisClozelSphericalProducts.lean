import Langlands.Shimura.Unitary.HarrisClozelRationalLevelTests
import Langlands.Shimura.Unitary.HarrisClozelSphericalMatching
import Langlands.Shimura.Unitary.HarrisClozelRegroupLevels
import Langlands.Shimura.Unitary.UnitaryChartIwasawa

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

open NumberField MeasureTheory Filter
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.JacquetLanglands
open scoped TensorProduct CategoryTheory.MonObj ENNReal NumberField

namespace Langlands.Shimura.HarrisClozel
open scoped PlaceFactor
open KottwitzLocal KottwitzUnramified UnitaryFundamentalLemma
open CentralSimpleUnitaryData (unitaryLevel unitaryLevel_isCompact unitaryLevel_isOpen)
open Classical

private theorem product_test {idx : Type*} [Fintype idx] {X : idx → Type*}
    [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    {G : Type*} [Group G] [TopologicalSpace G] (e : G ≃ₜ* ∀ i, X i)
    {K : ∀ i, Subgroup (X i)} {φ : ∀ i, X i → ℂ}
    (hφ : ∀ i, IsRationalLevelTest (K i) (φ i)) (L : Subgroup G)
    (hL : ∀ k ∈ L, ∀ i, e k i ∈ K i) :
    IsRationalLevelTest L (fun x => ∏ i, φ i (e x i)) :=
  (IsRationalLevelTest.prod hφ (Subgroup.pi Set.univ K) (fun _ hk i => hk i trivial)).comap
    e (fun k hk i _ => hL k hk i)

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [DivisionRing A]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
set_option hygiene false in
local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "GQ" => divisionRationalGroup D
local notation "G₀" => D.rationalUnitaryGroupScheme

variable [FiniteDimensional E A] (U : ∀ w, Subgroup (PlaceGroupPoints F Gd w))
  (q : Global.FinitePlace ℚ) {m : ℕ} (σ : Fin m ≃ FinitePlacesAbove E q)
  (φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ)

/-- The product of the CM tests over one rational prime in the order used for
restriction of scalars through the real subfield. -/
def divisionPrimeProduct (y : PlaceGroupPoints ℚ GQ (.inr q)) : ℂ :=
  ∏ i, finiteDivisionProduct (σ i).1 φ (placeFactorsFinEquiv D q σ y i)

/-- Adelic level compatibility implies local level compatibility in each CM coordinate. -/
theorem divisionGoodLevels_component {t : Finset (Global.FinitePlace ℚ)}
    (hc : HasCompatibleDivisionLevels D t U (divisionGoodLevels D)) (hq : q ∉ t)
    (y : PlaceGroupPoints ℚ GQ (.inr q)) (hy : y ∈ divisionGoodLevels D (.inr q))
    (v : FinitePlacesAbove E q) (w : FinitePlacesAbove F v.1) :
    finiteDivisionFactors (F := F) (A := A) v.1 (placeFactorsEquiv D q y v) w ∈ U (.inr w.1) := by
  let z : ∀ i, PlaceGroupPoints ℚ GQ i := Function.update (fun _ => 1) (.inr q) y
  have hz : ∀ᶠ i in cofinite, z i = 1 := by
    filter_upwards [eventually_cofinite_ne (.inr q : Place ℚ)] with i hi
    exact Function.update_of_ne hi _ _
  obtain ⟨b, hb⟩ := exists_atPlace_eq_of_eventually_one ℚ GQ z hz
  let x := (divisionRationalAdelicEquiv D).symm b
  have he : atPlace ℚ GQ (.inr q) (divisionRationalAdelicEquiv D x) = y := by
    unfold x
    rw [ContinuousMulEquiv.apply_symm_apply, hb]
    exact Function.update_self _ _ _
  rw [← he, finiteDivisionFactors_atPlace]
  exact (hc q hq x).mp (he.symm ▸ hy) v w

/-- Products of rational bi-invariant tests are spherical on the rational division
group at any prime outside the compatible exceptional set. -/
theorem isRationalLevelTest_divisionPrimeProduct {t : Finset (Global.FinitePlace ℚ)}
    (hc : HasCompatibleDivisionLevels D t U (divisionGoodLevels D)) (hq : q ∉ t)
    (hφ : ∀ v : FinitePlacesAbove E q, ∀ w : FinitePlacesAbove F v.1,
      IsRationalLevelTest (U (.inr w.1)) (φ w.1)) :
    IsRationalLevelTest (divisionGoodLevels D (.inr q)) (divisionPrimeProduct D q σ φ) := by
  let L (v : Global.FinitePlace E) := (Subgroup.pi Set.univ fun w : FinitePlacesAbove F v =>
    U (.inr w.1)).comap (finiteDivisionFactors (F := F) (A := A) v).toMonoidHom
  have hl (v : FinitePlacesAbove E q) : IsRationalLevelTest (L v.1) (finiteDivisionProduct v.1 φ) :=
    product_test (finiteDivisionFactors v.1) (K := fun w => U (.inr w.1)) (φ := fun w => φ w.1)
      (hφ v) _ (fun _ hk w => hk w trivial)
  have : ∀ i : Fin m, T2Space (((σ i).1.adicCompletion E ⊗[E] A)ˣ) := fun i =>
    (finiteDivisionFactors (F := F) (A := A) (σ i).1).toHomeomorph.isEmbedding.t2Space
  exact product_test (placeFactorsFinEquiv D q σ) (K := fun i => L (σ i).1)
    (φ := fun i => finiteDivisionProduct (σ i).1 φ) (fun i => hl (σ i)) _
    (fun y hy i w _ => divisionGoodLevels_component D U q hc hq y hy (σ i) w)

omit [FiniteDimensional E A] in
/-- Transfer a rational level test to a rational unitary level test at a good prime. -/
theorem exists_matching_unitaryLevelTest (hFL : UnitarySphericalFundamentalLemma)
    (hBC : UnitarySphericalBaseChangeExistence) (hq : IsDivisionGoodPlace D q)
    (mG : Measure (PlaceGroupPoints ℚ GQ (.inr q))) (mU : Measure (PlaceGroupPoints ℚ G₀ (.inr q)))
    [mG.IsHaarMeasure] [mU.IsHaarMeasure] [mG.IsMulRightInvariant] [mU.IsMulRightInvariant]
    (hG : mG (divisionGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ GQ (.inr q))) = 1)
    (hU : mU (unitaryGoodLevels D (.inr q) : Set (PlaceGroupPoints ℚ G₀ (.inr q))) = 1)
    {ψ : PlaceGroupPoints ℚ GQ (.inr q) → ℂ} (hψ : IsRationalLevelTest (divisionGoodLevels D (.inr q)) ψ) :
    ∃ f, IsRationalLevelTest (unitaryGoodLevels D (.inr q)) f ∧ IsLocallyConstant f ∧
      IsMatchingAt D (.inr q) mG mU ψ f := by
  obtain ⟨p, _, rfl⟩ := exists_eq_rationalPrimePlace q
  rw [divisionGoodLevels_of_isDivisionGoodPlace D hq] at hG hψ
  rw [unitaryGoodLevels_of_isDivisionGoodPlace D hq] at hU ⊢
  let c := divisionGoodChart D hq
  let e := divisionRationalChartContinuousEquiv D c
  have ht : IsRationalLevelTest (linearLevel F n p) (ψ ∘ e.symm) := by
    apply hψ.comap e.symm
    intro k hk
    apply (mem_divisionRationalChartLevel_iff_linearLevel D c _).mpr
    change e (e.symm k) ∈ linearLevel F n p
    rwa [e.apply_symm_apply]
  obtain ⟨a, ha⟩ := ht.exists_hecke (linearLevel_isOpen F n p)
  obtain ⟨B⟩ := hBC E F A n D p c hq.1
  have hm := isMatchingAt_spherical D p c mG mU hFL hq.1 B hG hU a
  have he : sphericalDivisionFunction D p c a = ψ := by
    funext y
    change complexHeckeFunction a (e y) = ψ y
    rw [ha, Function.comp_apply, e.symm_apply_apply]
  rw [he] at hm
  have hf := isRationalLevelTest_hecke (unitaryLevel_isCompact c) (B.hom a)
  exact ⟨_, hf, hf.locallyConstant (unitaryLevel_isOpen c), hm⟩

end Langlands.Shimura.HarrisClozel
