import Langlands.Shimura.Unitary.HarrisClozelTraceChart
import Langlands.Shimura.Unitary.HarrisClozelRegroupLevels
import Langlands.Shimura.Unitary.HarrisClozelPrimeCoordinates

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open NumberField Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.JacquetLanglands Langlands.Automorphic.Unramified.WeakInduction
open scoped TensorProduct CategoryTheory.MonObj NumberField Classical

namespace Langlands.Shimura.HarrisClozel
open scoped PlaceFactor
open KottwitzUnramified FiniteAlgebraUnits.PlaceChart

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [DivisionRing A]
  [Algebra E A] [Algebra F A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [FiniteDimensional F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {q : Global.FinitePlace ℚ} (c : UnramifiedChart D.toSecondKindInvolution q (r + 1))
local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "GQ" => divisionRationalGroup D
local notation "W" => FinitePlacesAbove F q

/-- The level in the division group at one place of the CM field, in the
splitting supplied by a rational unramified chart. -/
def chartSplitLevel (w : W) : Subgroup (PlaceGroupPoints F Gd (.inr w.1)) :=
  (integralOpenSubgroup A w.1 r (c.charts w)).toSubgroup

theorem mem_divisionRationalChartLevel_iff_split (y : PlaceGroupPoints ℚ GQ (.inr q)) :
    y ∈ divisionRationalChartLevel D c ↔ ∀ w : W, primeDivisionFactor D q w y ∈ chartSplitLevel D c w := by
  let u := FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ (.inr q)) y
  have he (w : W) : FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A)
      (placeCompletion F (.inr w.1)) (primeDivisionFactor D q w y) =
      PlaceTensor.placeUnitsEquiv (K := F) q A u w := MulEquiv.apply_symm_apply _ _
  change (chartEquiv c.charts u.val ∈ integralMatrices F q (r + 1) ∧
    chartEquiv c.charts u.inv ∈ integralMatrices F q (r + 1)) ↔ _
  rw [mem_integralMatrices, mem_integralMatrices]
  rw [← forall_and]
  refine forall_congr' fun w => ?_
  let e := FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (placeCompletion F (.inr w.1))
  let O := (w.1.adicCompletionIntegers F).toSubring.matrix (n := Fin (r + 1))
  change _ ↔ c.charts w (e (primeDivisionFactor D q w y)).val ∈ O ∧
    c.charts w (e (primeDivisionFactor D q w y)).inv ∈ O
  dsimp only [e]
  rw [he]
  rfl

variable [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [IsScalarTower E F A]
  [Algebra ℚ (Adeles E)] [FiniteDimensional E A] [Algebra.IsCentral F A]
local notation "AG" => AdelicGroupPoints F Gd

theorem primeDivisionFactor_divisionBlock (w : W) (x : AG) :
    primeDivisionFactor D q w (divisionBlock D q x) = atPlace F Gd (.inr w.1) x := by
  obtain ⟨⟨v, w⟩, rfl⟩ := (finitePlacesAboveTower (E := E) q).surjective w
  rw [primeDivisionFactor_tower]
  exact finiteDivisionFactors_atPlace D q v w x

theorem IsTraceChart.mem_divisionBlock (hc : IsTraceChart c) (x : AG) :
    divisionBlock D q x ∈ divisionGoodLevels D (.inr q) ↔
    ∀ w : W, atPlace F Gd (.inr w.1) x ∈ chartSplitLevel D c w := by
  rw [← hc.division, mem_divisionRationalChartLevel_iff_split]
  exact forall_congr' fun w => by rw [primeDivisionFactor_divisionBlock]

omit [IsTotallyComplex F] [Algebra ℚ A] [IsScalarTower ℚ F A] [Algebra.IsCentral F A] in
private theorem single_mem_levels (L : ∀ w : W, Subgroup (PlaceGroupPoints F Gd (.inr w.1)))
    (w : W) (g : PlaceGroupPoints F Gd (.inr w.1)) :
    (∀ v : W, atPlace F Gd (.inr v.1) (ofPlace F Gd (.inr w.1) g) ∈ L v) ↔ g ∈ L w := by
  constructor
  · intro h
    simpa only [atPlace_ofPlace_same] using h w
  · intro hg v
    by_cases h : v = w
    · subst v
      rwa [atPlace_ofPlace_same]
    rw [atPlace_ofPlace_of_ne F Gd _ _ (fun he => h (Subtype.ext (Sum.inr.inj he)))]
    exact (L v).one_mem

/-- Compatibility on adeles determines every local subgroup in every trace chart. -/
theorem IsTraceChart.splitLevel_eq (hc : IsTraceChart c) {t : Finset (Global.FinitePlace ℚ)}
    {U : ∀ w, Subgroup (PlaceGroupPoints F Gd w)}
    (h : HasCompatibleDivisionLevels D t U (divisionGoodLevels D)) (hq : q ∉ t) (w : W) :
    chartSplitLevel D c w = U (.inr w.1) := by
  ext g
  rw [← single_mem_levels (chartSplitLevel D c) w g,
    ← single_mem_levels (fun v : W => U (.inr v.1)) w g, ← IsTraceChart.mem_divisionBlock D c hc]
  unfold divisionBlock
  rw [h q hq]
  constructor
  · intro ht v
    obtain ⟨⟨u, v⟩, rfl⟩ := (finitePlacesAboveTower (E := E) q).surjective v
    exact ht u v
  · exact fun ht u v => ht (finitePlacesAboveTower q ⟨u, v⟩)

end Langlands.Shimura.HarrisClozel
