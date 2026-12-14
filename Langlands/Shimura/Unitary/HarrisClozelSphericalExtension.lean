import Langlands.Shimura.Unitary.HarrisClozelSphericalProducts
import Langlands.Shimura.Unitary.HarrisClozelExtendedComparison

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

open NumberField MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.JacquetLanglands
open scoped TensorProduct CategoryTheory.MonObj ENNReal NumberField Classical

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal KottwitzUnramified UnitaryFundamentalLemma FiniteUnitary
open Langlands.Automorphic.GroupSchemeFunctions

section Measures
open _root_.AlgebraicGeometry
variable (K : Type) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (L : ∀ i, Subgroup (PlaceGroupPoints K G i))

/-- Local comparison measure, normalized at every place with compact open level. -/
def levelPointHaar (v : Place K) : Measure (PlaceGroupPoints K G v) :=
  if h : IsOpen (L v : Set (PlaceGroupPoints K G v)) ∧ IsCompact (L v : Set (PlaceGroupPoints K G v)) then
    Measure.haarMeasure ⟨⟨L v, h.2⟩, by
      change (interior (L v : Set (PlaceGroupPoints K G v))).Nonempty
      rw [h.1.interior_eq]
      exact ⟨1, (L v).one_mem⟩⟩
  else Measure.haar

theorem levelPointHaar_isHaar (v : Place K) : (levelPointHaar K G L v).IsHaarMeasure := by
  unfold levelPointHaar
  split <;> infer_instance

theorem levelPointHaar_volume (v : Place K) (ho : IsOpen (L v : Set (PlaceGroupPoints K G v)))
    (hc : IsCompact (L v : Set (PlaceGroupPoints K G v))) :
    levelPointHaar K G L v (L v : Set (PlaceGroupPoints K G v)) = 1 := by
  rw [levelPointHaar, dite_eq_left ⟨ho, hc⟩]
  exact Measure.haarMeasure_self

theorem levelPointHaar_rightInvariant [(Measure.haar : Measure (AdelicGroupPoints K G)).IsMulRightInvariant]
    (v : Place K) : (levelPointHaar K G L v).IsMulRightInvariant := by
  let T : Finset (Place K) := {v}
  let j : T := ⟨v, Finset.mem_singleton_self v⟩
  let _ : ∀ i, (levelPointHaar K G L i).IsHaarMeasure := levelPointHaar_isHaar K G L
  have h := (splitProductMeasure_rightInvariant_factors K G T T.equivFin.symm
    (fun k => levelPointHaar K G L (T.equivFin.symm k)) Measure.haar).1 (T.equivFin j)
  rw [Equiv.symm_apply_apply] at h
  exact h

end Measures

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
local notation "aD" => levelPointHaar ℚ GQ (divisionGoodLevels D)
local notation "aU" => levelPointHaar ℚ G₀ (unitaryGoodLevels D)

variable [FiniteDimensional E A] {m : Global.FinitePlace ℚ → ℕ}
  (σ : ∀ q, Fin (m q) ≃ FinitePlacesAbove E q)

/-- Extend the comparison at the selected primes by arbitrary rational spherical
products at the new primes. The measures are independent of all the tests. -/
theorem exists_spherical_matchingExtension (hFL : UnitarySphericalFundamentalLemma)
    (hBC : UnitarySphericalBaseChangeExistence) (hG : IsConnectedReductive Gd)
    (hG₀ : IsConnectedReductive G₀) (t T : Finset (Global.FinitePlace ℚ))
    (ht : divisionBadPlaces D ⊆ Finset.univ.disjSum t)
    (U : ∀ w, Subgroup (PlaceGroupPoints F Gd w))
    (ho : ∀ w : Global.FinitePlace F, (.inr w : Place F) ∉ divisionTestPlaces E F t →
      IsOpen (U (.inr w) : Set (PlaceGroupPoints F Gd (.inr w))))
    (hc : HasCompatibleDivisionLevels D t U (divisionGoodLevels D))
    (φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ)
    (f : ∀ v : Global.FinitePlace E, (D.involution.baseChange (v.adicCompletion E)).unitary → ℂ)
    (hφ : ∀ w : Global.FinitePlace F, (.inr w : Place F) ∈ divisionTestPlaces E F T →
      (.inr w : Place F) ∉ divisionTestPlaces E F t → IsRationalLevelTest (U (.inr w)) (φ w)) :
    ∃ u, IsMatchingExtension D σ (fun q => aD (.inr q)) (fun q => aU (.inr q)) t T φ f u ∧
      ∀ q ∈ T, q ∉ t → IsRationalLevelTest (unitaryGoodLevels D (.inr q)) (u q) := by
  have : (Measure.haar : Measure (AdelicGroupPoints F Gd)).IsMulRightInvariant :=
    adelicHaarUnimodularity.2 F Gd hG
  have : (Measure.haar : Measure (AdelicGroupPoints ℚ GQ)).IsMulRightInvariant :=
    isMulRightInvariant_of_continuousMulEquiv (divisionRationalAdelicEquiv D).symm
      (Measure.haar : Measure (AdelicGroupPoints F Gd)) _
  have : (Measure.haar : Measure (AdelicGroupPoints ℚ G₀)).IsMulRightInvariant :=
    adelicHaarUnimodularity.2 ℚ G₀ hG₀
  have hex (q : Global.FinitePlace ℚ) (hq : q ∈ T) (hq' : q ∉ t) :
      ∃ g, IsRationalLevelTest (unitaryGoodLevels D (.inr q)) g ∧ IsLocallyConstant g ∧
        IsMatchingAt D (.inr q) (aD (.inr q)) (aU (.inr q)) (divisionPrimeProduct D q (σ q) φ) g := by
    have hb : (.inr q : Place ℚ) ∉ divisionBadPlaces D := fun h => hq' (Finset.inr_mem_disjSum.mp (ht h))
    obtain ⟨r, he, hh⟩ := exists_isDivisionGoodPlace_of_not_mem D hb
    cases he
    have := levelPointHaar_isHaar ℚ GQ (divisionGoodLevels D) (.inr q)
    have := levelPointHaar_isHaar ℚ G₀ (unitaryGoodLevels D) (.inr q)
    have := levelPointHaar_rightInvariant ℚ GQ (divisionGoodLevels D) (.inr q)
    have := levelPointHaar_rightInvariant ℚ G₀ (unitaryGoodLevels D) (.inr q)
    apply exists_matching_unitaryLevelTest D q hFL hBC hh _ _
      (levelPointHaar_volume ℚ GQ _ _ (isOpen_divisionGoodLevels D _) (isCompact_divisionGoodLevels D hh))
      (levelPointHaar_volume ℚ G₀ _ _ (isOpen_unitaryGoodLevels D _) (isCompact_unitaryGoodLevels D hh))
    apply isRationalLevelTest_divisionPrimeProduct D U q (σ q) φ hc hq'
    intro v w
    apply hφ w.1 <;> rw [inr_mem_divisionTestPlaces, finitePlacesAbove_under v.1 w,
      finitePlacesAbove_under q v] <;> assumption
  choose g hg using hex
  let u := fun q => if h : q ∈ T ∧ q ∉ t then g q h.1 h.2 else finiteUnitaryProduct D q (σ q) f
  refine ⟨u, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro q hq
    exact dite_eq_right (fun h => h.2 hq)
  · intro w hw hw'
    exact ⟨(hφ w hw hw').locallyConstant (ho w hw'), (hφ w hw hw').compact⟩
  · intro q hq hq'
    dsimp only [u]
    rw [dite_eq_left ⟨hq, hq'⟩]
    exact ⟨⟨(hg q hq hq').2.1, (hg q hq hq').1.compact⟩, (hg q hq hq').2.2⟩
  · intro q hq hq'
    dsimp only [u]
    rw [dite_eq_left ⟨hq, hq'⟩]
    exact (hg q hq hq').1

end Langlands.Shimura.HarrisClozel
