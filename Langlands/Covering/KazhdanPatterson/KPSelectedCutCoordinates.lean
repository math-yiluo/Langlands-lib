import Langlands.Covering.KazhdanPatterson.KPSelectedEulerRectangle
import Langlands.Covering.KazhdanPatterson.KPSelectedPlaceIdeles
import Langlands.Covering.KazhdanPatterson.KPSimpleSelectedIntegral

/-! # Adelic and idelic coordinates of a selected cut rectangle -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open KTheory NumberField Set Langlands.Global
open scoped Classical

universe u

variable {K : Type u} [Field K] [NumberField K] (S : Finset (Langlands.Global.FinitePlace K))

local notation "I" => KPSelectedProductIndex S
local notation "F" => KPSelectedProductCompletion S
local notation "P" => kpSelectedCoverPlaces S
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => KTheory.placeCompletion K
local notation "e" => _root_.IdeleGroup.equivAdeleRingUnits (K := K)

/-- Convert a selected index in cover coordinates to its Haar product index. -/
def kpSelectedCoverIndex (v : P) : I := by
  rcases v with ⟨v | w, h⟩
  · exact .inr ⟨v, Finset.inl_mem_disjSum.mp h⟩
  · exact .inl w

/-- Express the Haar product coordinates in the completions of the cover. -/
def kpSelectedProductToCover (x : ∀ j : I, F j) (v : P) : L v.1 := by
  rcases v with ⟨v | w, h⟩
  · exact (finitePlaceCompletionRingEquiv v).symm (x (.inr ⟨v, Finset.inl_mem_disjSum.mp h⟩))
  · exact x (.inl w)

theorem kpSelectedProductToCover_comp (x : mixedEmbedding.mixedSpace K ×
    (∀ v : S, FiniteCompletion K v.1)) :
    kpSelectedProductToCover S (kpSelectedProductCoordinates S x) =
      kpSelectedCoverCoordinates S x := by
  funext v
  obtain ⟨v | w, hv⟩ := v <;> rfl

theorem continuous_kpSelectedProductToCover : Continuous (kpSelectedProductToCover S) := by
  have h := (continuous_kpSelectedCoverCoordinates S).comp
    (kpSelectedProductCoordinates S).symm.continuous
  convert h using 1
  funext x
  change kpSelectedProductToCover S x =
    kpSelectedCoverCoordinates S ((kpSelectedProductCoordinates S).symm x)
  rw [← kpSelectedProductToCover_comp, Homeomorph.apply_symm_apply]

@[simp]
theorem kpSelectedProductToCover_zero : kpSelectedProductToCover S 0 = 0 := by
  funext v
  rcases v with ⟨v | w, hv⟩
  · exact map_zero (finitePlaceCompletionRingEquiv v).symm
  · rfl

/-- The adele assembled from the selected coordinates, with zero elsewhere. -/
def kpSelectedProductAdele (x : ∀ j : I, F j) : Adeles K :=
  ∑ v : P, kpAdeleSingle v.1 (kpSelectedProductToCover S x v)

theorem kpAdeleEval_kpSelectedProductAdele_mem (x : ∀ j : I, F j) (v : P) :
    kpAdeleEval v.1 (kpSelectedProductAdele S x) = kpSelectedProductToCover S x v := by
  rw [kpSelectedProductAdele, map_sum, Finset.sum_eq_single v]
  · exact kpAdeleEval_kpAdeleSingle_self v.1 _
  · intro w _ hw
    rw [kpAdeleEval_kpAdeleSingle, Pi.single_eq_of_ne (Ne.symm (Subtype.coe_ne_coe.mpr hw))]
  · simp

theorem kpAdeleEval_kpSelectedProductAdele_notMem (x : ∀ j : I, F j) {v : V} (hv : v ∉ P) :
    kpAdeleEval v (kpSelectedProductAdele S x) = 0 := by
  rw [kpSelectedProductAdele, map_sum]
  apply Finset.sum_eq_zero
  intro w _
  have hne : v ≠ w.1 := fun h => hv (h.symm ▸ w.2)
  rw [kpAdeleEval_kpAdeleSingle, Pi.single_eq_of_ne hne]

/-- The places where a cut rectangle uses the inverse coordinate. -/
def kpSelectedRectangleTailPlaces (a : ∀ j : I, Option (F j)ˣ) : Set V :=
  {v | ∃ hv : v ∈ P, (a (kpSelectedCoverIndex S ⟨v, hv⟩)).isSome}

theorem kpSelectedRectangleTailPlaces_subset (a : ∀ j : I, Option (F j)ˣ) :
    kpSelectedRectangleTailPlaces S a ⊆ (P : Set V) :=
  fun _ h => h.choose

theorem mem_kpSelectedRectangleTailPlaces (a : ∀ j : I, Option (F j)ˣ) (v : P) :
    v.1 ∈ kpSelectedRectangleTailPlaces S a ↔ (a (kpSelectedCoverIndex S v)).isSome :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨v.2, h⟩⟩

theorem kpSelectedRectangleTailPlaces_eq (a : ∀ j : I, Option (F j)ˣ)
    (ha : ∀ j, (a j).isSome) : kpSelectedRectangleTailPlaces S a = (P : Set V) :=
  Set.Subset.antisymm (kpSelectedRectangleTailPlaces_subset S a) fun v hv =>
    (mem_kpSelectedRectangleTailPlaces S a ⟨v, hv⟩).mpr (ha _)

/-- The product-coordinate formula for the argument of the selected Bruhat remainder. -/
theorem kpSimpleSelectedBruhatCoordinates_cut (a : ∀ j : I, Option (F j)ˣ) (x : ∀ j : I, F j) :
    kpSimpleSelectedBruhatCoordinates P (kpSelectedRectangleTailPlaces S a)
      (kpSelectedProductAdele S x) =
      kpSelectedProductToCover S (kpSelectedRectangleCoordinate S a x) := by
  funext v
  rw [kpSimpleSelectedBruhatCoordinates, kpAdeleEval_kpSelectedProductAdele_mem,
    mem_kpSelectedRectangleTailPlaces]
  rcases v with ⟨v | w, hv⟩
  · let j : I := .inr ⟨v, Finset.inl_mem_disjSum.mp hv⟩
    let b := (finitePlaceCompletionRingEquiv v).symm
    change @ite _ ((a j).isSome = true) (Classical.propDecidable _) (b (x j))⁻¹ (b (x j)) =
      b (kpSelectedCutCoordinate (a j) (x j))
    cases a j <;> simp [kpSelectedCutCoordinate]
    · rfl
    · exact (map_inv₀ b (x j)).symm
  · let j : I := .inl w
    change @ite _ ((a j).isSome = true) (Classical.propDecidable _) (x j)⁻¹ (x j) =
      kpSelectedCutCoordinate (a j) (x j)
    cases a j <;> simp [kpSelectedCutCoordinate]

/-- Pack a sum-indexed tuple of units into the infinite and finite blocks. -/
def kpSelectedProductUnits (b : ∀ j : I, (F j)ˣ) : KPSelectedPlaceUnits S :=
  (fun w => b (.inl w), fun v => b (.inr v))

/-- On a tail use the inverse of its coordinate as a unit. The rectangle hypothesis
ensures that this coordinate is nonzero. The compact piece contributes one. -/
def kpSelectedInverseUnit {M : Type u} [Field M] (a : Option Mˣ) (x : M) : Mˣ :=
  match a with
  | none => 1
  | some _ => if hx : x ≠ 0 then (Units.mk0 x hx)⁻¹ else 1

theorem kpSelectedInverseUnit_some {M : Type u} [Field M] (b : Mˣ) {x : M} (hx : x ≠ 0) :
    kpSelectedInverseUnit (some b) x = (Units.mk0 x hx)⁻¹ := by
  simp [kpSelectedInverseUnit, hx]

theorem kpNormPowerTail_coord_ne_zero {M : Type u} [NormedField M] {n : ℕ} {a : Mˣ} {x : M}
    (hx : x ∈ kpNormPowerTail n a) : x ≠ 0 := by
  intro h
  have hnorm : 1 < ‖x‖ := hx.1
  rw [h, norm_zero] at hnorm
  exact not_lt_of_ge zero_le_one hnorm

private theorem kpSelectedInverseUnit_val {M : Type u} [NormedField M] {n : ℕ}
    {a : Option Mˣ} {x : M} (hx : x ∈ kpSelectedCutRegion n a) :
    (kpSelectedInverseUnit a x : M) = if a.isSome then x⁻¹ else 1 := by
  cases a with
  | none => rfl
  | some b =>
    rw [kpSelectedInverseUnit_some b (kpNormPowerTail_coord_ne_zero hx)]
    rfl

/-- The idèle made of the inverse coordinates on the tails and one at all other places. -/
def kpSelectedRectangleInverseUnits (a : ∀ j : I, Option (F j)ˣ) (x : ∀ j : I, F j) :
    KPSelectedPlaceUnits S :=
  kpSelectedProductUnits S fun j => kpSelectedInverseUnit (a j) (x j)

/-- The idèle representatives of the inverse tail classes, with one on compact pieces. -/
def kpSelectedRectangleRepresentativeUnits (a : ∀ j : I, Option (F j)ˣ) :
    KPSelectedPlaceUnits S :=
  kpSelectedProductUnits S fun j => ((a j).getD 1)⁻¹

private theorem kpAdeleEval_selectedIdele_inl (b : KPSelectedPlaceUnits S)
    (v : Langlands.Global.FinitePlace K) :
    kpAdeleEval (.inl v) (e (kpSelectedPlaceIdele S b : _root_.IdeleGroup K) : Adeles K) =
      (finitePlaceCompletionRingEquiv v).symm
        (((_root_.IdeleGroup.finiteComponent v) (kpSelectedPlaceIdele S b : _root_.IdeleGroup K) :
          (FiniteCompletion K v)ˣ) : FiniteCompletion K v) :=
  rfl

private theorem kpAdeleEval_selectedIdele_inr (b : KPSelectedPlaceUnits S)
    (w : NumberField.InfinitePlace K) :
    kpAdeleEval (.inr w) (e (kpSelectedPlaceIdele S b : _root_.IdeleGroup K) : Adeles K) =
      (b.1 w : w.Completion) :=
  congrArg Units.val (kpSelectedPlaceIdele_infinite S b w)

/-- Evaluating the idèle of inverse coordinates gives the inverse on the tails
of the rectangle and one off those tails. -/
def KPSelectedCutCoordinatesStatement : Prop :=
  ∀ (n : ℕ) (a : ∀ j : I, Option (F j)ˣ) (x : ∀ j : I, F j),
    x ∈ kpSelectedCutRectangle S n a →
    let T := kpSelectedRectangleTailPlaces S a
    let t := kpSelectedProductAdele S x
    let b := e (kpSelectedPlaceIdele S (kpSelectedRectangleInverseUnits S a x) : _root_.IdeleGroup K)
    (∀ v ∈ T, kpAdeleEval v (b : Adeles K) = (kpAdeleEval v t)⁻¹) ∧
      (∀ v ∉ T, kpAdeleEval v (b : Adeles K) = 1)

theorem kpSelectedCutCoordinates : KPSelectedCutCoordinatesStatement S := by
  intro n a x hx T t b
  let u := kpSelectedRectangleInverseUnits S a x
  have hval (v : P) : kpAdeleEval v.1 (b : Adeles K) =
      if v.1 ∈ T then (kpAdeleEval v.1 t)⁻¹ else 1 := by
    rw [show t = kpSelectedProductAdele S x from rfl, kpAdeleEval_kpSelectedProductAdele_mem,
      show v.1 ∈ T ↔ (a (kpSelectedCoverIndex S v)).isSome from mem_kpSelectedRectangleTailPlaces S a v]
    rcases v with ⟨v | w, hv⟩
    · let q : S := ⟨v, Finset.inl_mem_disjSum.mp hv⟩
      let j : I := .inr q
      let B := (finitePlaceCompletionRingEquiv v).symm
      change kpAdeleEval (.inl v) (e (kpSelectedPlaceIdele S u : _root_.IdeleGroup K) : Adeles K) =
        @ite _ ((a j).isSome = true) (Classical.propDecidable _) (B (x j))⁻¹ 1
      rw [kpAdeleEval_selectedIdele_inl, kpSelectedPlaceIdele_finite (v := q)]
      change B (kpSelectedInverseUnit (a j) (x j) : F j) = _
      by_cases hj : (a j).isSome
      · simp only [kpSelectedInverseUnit_val (hx j (mem_univ j)), ite_eq_left hj]
        exact map_inv₀ B (x j)
      · simp only [kpSelectedInverseUnit_val (hx j (mem_univ j)), ite_eq_right hj]
        exact map_one B
    · let j : I := .inl w
      change kpAdeleEval (.inr w) (e (kpSelectedPlaceIdele S u : _root_.IdeleGroup K) : Adeles K) =
        @ite _ ((a j).isSome = true) (Classical.propDecidable _) (x j)⁻¹ 1
      rw [kpAdeleEval_selectedIdele_inr]
      change (kpSelectedInverseUnit (a j) (x j) : F j) = _
      by_cases hj : (a j).isSome
      · simp only [kpSelectedInverseUnit_val (hx j (mem_univ j)), ite_eq_left hj]
      · simp only [kpSelectedInverseUnit_val (hx j (mem_univ j)), ite_eq_right hj]
  refine ⟨fun v hv => (hval ⟨v, kpSelectedRectangleTailPlaces_subset S a hv⟩).trans
    (ite_eq_left hv), fun v hv => ?_⟩
  by_cases hvP : v ∈ P
  · exact (hval ⟨v, hvP⟩).trans (ite_eq_right hv)
  rcases v with v | w
  · have hvS : v ∉ S := fun h => hvP (Finset.inl_mem_disjSum.mpr h)
    change kpAdeleEval (.inl v) (e (kpSelectedPlaceIdele S u : _root_.IdeleGroup K) : Adeles K) = 1
    simp only [kpAdeleEval_selectedIdele_inl, kpSelectedPlaceIdele_finite_of_notMem S u v hvS,
      Units.val_one, map_one]
    rfl
  · exact (hvP (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))).elim

end Langlands.KazhdanPatterson
