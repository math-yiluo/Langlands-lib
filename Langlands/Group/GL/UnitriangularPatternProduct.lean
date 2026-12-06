import Langlands.Group.GL.UnitriangularEntryPattern

/-! # Multiplication along a partition of the upper entries -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GeneralLinear

open MeasureTheory HarmonicAnalysis

universe u

variable {r : ℕ} {R : Type u} [CommRing R]

/-- The inclusion between two pattern subgroups with nested supports. -/
def unitriangularPatternInclusion {P Q : Fin r → Fin r → Prop}
    {hP : ∀ ⦃i k j⦄, P i k → P k j → P i j} {hQ : ∀ ⦃i k j⦄, Q i k → Q k j → Q i j}
    (h : ∀ i j, P i j → Q i j) :
    unitriangularPattern (R := R) P hP →* unitriangularPattern (R := R) Q hQ :=
  Subgroup.inclusion fun _ ha ij hij => ha ij (fun hp => hij (h _ _ hp))

variable (P Q T : Fin r → Fin r → Prop)
  (hP : ∀ ⦃i k j⦄, P i k → P k j → P i j) (hQ : ∀ ⦃i k j⦄, Q i k → Q k j → Q i j)
  (hT : ∀ ⦃i k j⦄, T i k → T k j → T i j)
  (hU : ∀ i j, T i j ↔ P i j ∨ Q i j)

local notation "Entries" => UnitriangularPatternEntry

/-- The coordinate partition associated to disjoint patterns with union `T`. -/
def unitriangularPatternPartition [DecidableRel P]
    (hPQ : ∀ i j, P i j → Q i j → False) : Entries T ≃ Entries P ⊕ Entries Q where
  toFun ij := if h : P ij.val.val.1 ij.val.val.2 then Sum.inl ⟨ij.val, h⟩
    else Sum.inr ⟨ij.val, ((hU _ _).1 ij.property).resolve_left h⟩
  invFun := Sum.elim (fun ij => ⟨ij.val, (hU _ _).2 (Or.inl ij.property)⟩)
    (fun ij => ⟨ij.val, (hU _ _).2 (Or.inr ij.property)⟩)
  left_inv ij := by dsimp; split_ifs <;> rfl
  right_inv x := by
    rcases x with ij | ij
    · simp [ij.property]
    · have h : ¬ P ij.val.val.1 ij.val.val.2 := fun hp => hPQ _ _ hp ij.property
      simp [h]

/-- Multiplication of elements of the two patterns as an element of their union. -/
def unitriangularPatternProduct
    (a : unitriangularPattern (R := R) P hP) (b : unitriangularPattern (R := R) Q hQ) :
    unitriangularPattern (R := R) T hT :=
  unitriangularPatternInclusion (hQ := hT) (fun i j (hp : P i j) => (hU i j).2 (Or.inl hp)) a *
    unitriangularPatternInclusion (hQ := hT) (fun i j (hq : Q i j) => (hU i j).2 (Or.inr hq)) b

@[simp] theorem unitriangularPatternProduct_val
    (a : unitriangularPattern (R := R) P hP) (b : unitriangularPattern (R := R) Q hQ) :
    (unitriangularPatternProduct P Q T hP hQ hT hU a b).val = a.val * b.val := rfl

variable [DecidableRel P] [DecidableRel Q] [DecidableRel T]
  (hPQ : ∀ i j, P i j → Q i j → False)

local notation "part" => unitriangularPatternPartition P Q T hU hPQ

omit [DecidableRel T] in
private theorem coordinate_partition_add (X : Entries T → R) (ij : Entries T) :
    unitriangularPatternExtension P (fun i => X ((part).symm (.inl i))) ij.val +
      unitriangularPatternExtension Q (fun i => X ((part).symm (.inr i))) ij.val = X ij := by
  rcases (hU _ _).1 ij.property with hp | hq
  · have hnq : ¬ Q ij.val.val.1 ij.val.val.2 := hPQ _ _ hp
    simp [unitriangularPatternExtension, unitriangularPatternPartition, hp, hnq]
  · have hnp : ¬ P ij.val.val.1 ij.val.val.2 := fun hp => hPQ _ _ hp hq
    simp [unitriangularPatternExtension, unitriangularPatternPartition, hq, hnp]

private def patternProductEntries (X : Entries T → R) : Entries T → R :=
  unitriangularPatternEquiv T hT <|
    unitriangularPatternProduct P Q T hP hQ hT hU
      ((unitriangularPatternEquiv P hP).symm fun i => X ((part).symm (.inl i)))
      ((unitriangularPatternEquiv Q hQ).symm fun i => X ((part).symm (.inr i)))

private theorem patternProductEntries_apply (X : Entries T → R) (ij : Entries T) :
    patternProductEntries P Q T hP hQ hT hU hPQ X ij = X ij +
      ∑ k : {k : Fin r // ij.1.1.1 < k ∧ k < ij.1.1.2},
        unitriangularPatternExtension P (fun i => X ((part).symm (.inl i))) ⟨(ij.1.1.1, k), k.2.1⟩ *
          unitriangularPatternExtension Q (fun i => X ((part).symm (.inr i))) ⟨(k, ij.1.1.2), k.2.2⟩ := by
  simp only [patternProductEntries, unitriangularPatternEquiv_apply, unitriangularPatternProduct_val,
    unitriangularEntryEquiv_mul, unitriangularPatternEquiv_symm_entry,
    coordinate_partition_add P Q T hU hPQ X ij]

section Measure

variable [TopologicalSpace R] [IsTopologicalRing R] [MeasurableSpace R] [BorelSpace R]
  [SecondCountableTopology R]

include hPQ in
/-- In the entry charts, multiplying two disjoint patterns whose union is transitive takes
product measure to the entry measure of the union. -/
theorem measurePreserving_unitriangularPatternProduct (μ : Measure R) [SigmaFinite μ]
    [μ.IsAddLeftInvariant] :
    MeasurePreserving
      (fun X : (Entries P → R) × (Entries Q → R) =>
        unitriangularPatternEquiv T hT (unitriangularPatternProduct P Q T hP hQ hT hU
          ((unitriangularPatternEquiv P hP).symm X.1) ((unitriangularPatternEquiv Q hQ).symm X.2)))
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) (Measure.pi fun _ => μ) := by
  let eP := unitriangularPatternHomeomorph (R := R) P hP
  let eQ := unitriangularPatternHomeomorph (R := R) Q hQ
  let eT := unitriangularPatternHomeomorph (R := R) T hT
  let product := patternProductEntries (R := R) P Q T hP hQ hT hU hPQ
  let corr (X : Entries T → R) := product X - X
  have hcontIncl {A B : Fin r → Fin r → Prop}
      {hA : ∀ ⦃i k j⦄, A i k → A k j → A i j} {hB : ∀ ⦃i k j⦄, B i k → B k j → B i j}
      (h : ∀ i j, A i j → B i j) :
      Continuous (unitriangularPatternInclusion (R := R) (hP := hA) (hQ := hB) h) :=
    Continuous.subtype_mk continuous_subtype_val _
  have hcontP : Continuous (fun X : Entries T → R => eP.symm fun i => X ((part).symm (.inl i))) :=
    eP.symm.continuous.comp (continuous_pi fun i => continuous_apply _)
  have hcontQ : Continuous (fun X : Entries T → R => eQ.symm fun i => X ((part).symm (.inr i))) :=
    eQ.symm.continuous.comp (continuous_pi fun i => continuous_apply _)
  have hcont : Continuous corr := (eT.continuous.comp
    (((hcontIncl _).comp hcontP).mul ((hcontIncl _).comp hcontQ))).sub continuous_id
  have hdep (ij : Entries T) (X Y : Entries T → R)
      (h : ∀ kl : Entries T, unitriangularEntryGap kl.val < unitriangularEntryGap ij.val → X kl = Y kl) :
      corr X ij = corr Y ij := by
    change product X ij - X ij = product Y ij - Y ij
    simp only [product, patternProductEntries_apply, add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro k _
    have hp : unitriangularPatternExtension P (fun i => X ((part).symm (.inl i))) ⟨(ij.1.1.1, k), k.2.1⟩ =
        unitriangularPatternExtension P (fun i => Y ((part).symm (.inl i))) ⟨(ij.1.1.1, k), k.2.1⟩ := by
      by_cases hp : P ij.val.val.1 k.val
      · simp only [unitriangularPatternExtension, dite_eq_left hp]
        exact h _ (unitriangularEntryGap_left ij.val k.2.1 k.2.2)
      · simp only [unitriangularPatternExtension, dite_eq_right hp]
    have hq : unitriangularPatternExtension Q (fun i => X ((part).symm (.inr i))) ⟨(k, ij.1.1.2), k.2.2⟩ =
        unitriangularPatternExtension Q (fun i => Y ((part).symm (.inr i))) ⟨(k, ij.1.1.2), k.2.2⟩ := by
      by_cases hq : Q k.val ij.val.val.2
      · simp only [unitriangularPatternExtension, dite_eq_left hq]
        exact h _ (unitriangularEntryGap_right ij.val k.2.1 k.2.2)
      · simp only [unitriangularPatternExtension, dite_eq_right hq]
    rw [hp, hq]
  have hmp := finiteTriangularTranslation (Entries T) (fun _ => R) (fun _ => μ)
    (fun ij => unitriangularEntryGap ij.val) corr hcont.measurable hdep
  have hproduct : MeasurePreserving product (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
    have he : (fun X ij => corr X ij + X ij) = product := by
      funext X ij
      exact sub_add_cancel _ _
    rwa [he] at hmp
  have hassemble := (measurePreserving_piCongrLeft (fun _ : Entries T => μ) (part).symm).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Entries P ⊕ Entries Q => μ))
  convert hproduct.comp hassemble using 2
  funext X
  simp only [product, patternProductEntries, Function.comp_apply,
    MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  rfl

end Measure

end Langlands.GeneralLinear
