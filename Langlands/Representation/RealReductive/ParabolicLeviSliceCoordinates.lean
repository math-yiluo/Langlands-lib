import Langlands.Representation.RealReductive.ParabolicInducingSlice
import Langlands.Representation.RealReductive.ParabolicZeroLeviSlice
import Langlands.Representation.RealReductive.ZeroGroupHaar

/-! # Product coordinates on the Levi slice -/

noncomputable section

open Langlands.LinearLieGroup MeasureTheory MeasureTheory.Measure

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)

private def splitPartExpHom : Multiplicative P.splitPart →* G where
  toFun H := P.splitPartExp H.toAdd
  map_one' := congrArg Subtype.val P.splitPartExp_zero
  map_mul' H H' := congrArg Subtype.val (P.splitPartExp_add H.toAdd H'.toAdd)

/-- Split directions whose exponentials belong to the ambient zero group. -/
def splitPartSlice : Subgroup (Multiplicative P.splitPart) :=
  R.zeroGroup.comap P.splitPartExpHom

theorem isClosed_splitPartSlice : IsClosed (P.splitPartSlice : Set (Multiplicative P.splitPart)) :=
  R.isClosed_zeroGroup.preimage (continuous_subtype_val.comp P.continuous_splitPartExp)

theorem locallyCompactSpace_splitPartSlice : LocallyCompactSpace P.splitPartSlice := by
  let : LocallyCompactSpace (Multiplicative P.splitPart) :=
    LocallyCompactSpace.of_finiteDimensional_of_complete ℝ P.splitPart
  exact P.isClosed_splitPartSlice.locallyCompactSpace

theorem secondCountableTopology_splitPartSlice : SecondCountableTopology P.splitPartSlice := by
  let : SecondCountableTopology (Multiplicative P.splitPart) :=
    TopologicalSpace.Subtype.secondCountableTopology (P.splitPart : Set A)
  exact TopologicalSpace.Subtype.secondCountableTopology
    (P.splitPartSlice : Set (Multiplicative P.splitPart))

/-- Regard an element of the Levi slice as an element of the full Levi subgroup. -/
def leviSliceToLevi : P.leviSlice →* P.leviSubgroup where
  toFun z := ⟨(z : R.zeroGroup), z.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_leviSliceToLevi : Continuous P.leviSliceToLevi :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem splitCoord_mem_splitPartSlice (z : P.leviSlice) :
    Multiplicative.ofAdd (P.splitCoord (P.leviSliceToLevi z)) ∈ P.splitPartSlice := by
  let l := P.leviSliceToLevi z
  have hm := P.zeroLeviSubgroup_le_zeroGroup (P.zeroLeviPart l).property
  have hz : (l : G) ∈ R.zeroGroup := z.val.property
  have he := P.zeroLeviPart_mul_splitPartExp l
  change (P.splitPartExp (P.splitCoord l) : G) ∈ R.zeroGroup
  have h := R.zeroGroup.mul_mem (R.zeroGroup.inv_mem hm) hz
  rwa [← he, inv_mul_cancel_left] at h

/-- Multiplication `m exp H` identifies `M × A₀` with the Levi slice in `⁰G`. -/
def leviSliceCoordinates : (P.zeroLeviSubgroup × P.splitPartSlice) ≃ₜ* P.leviSlice where
  toFun p :=
    ⟨⟨(p.1 : G) * (P.splitPartExp p.2.val.toAdd : G),
      R.zeroGroup.mul_mem (P.zeroLeviSubgroup_le_zeroGroup p.1.property) p.2.property⟩,
      P.leviSubgroup.mul_mem p.1.property.1
        (P.splitPartExp p.2.val.toAdd).property⟩
  invFun z := (P.zeroLeviPart (P.leviSliceToLevi z),
    ⟨Multiplicative.ofAdd (P.splitCoord (P.leviSliceToLevi z)),
      P.splitCoord_mem_splitPartSlice z⟩)
  left_inv p := by
    let m : P.leviSubgroup := ⟨p.1, p.1.property.1⟩
    apply Prod.ext
    · apply Subtype.ext
      exact P.zeroLeviPart_mul_splitPartExp_of_mem (m := m) p.1.property p.2.val.toAdd
    · apply Subtype.ext
      exact congrArg Multiplicative.ofAdd
        (P.splitCoord_mul_splitPartExp (m := m) p.1.property p.2.val.toAdd)
  right_inv z :=
    Subtype.ext (Subtype.ext (P.zeroLeviPart_mul_splitPartExp (P.leviSliceToLevi z)))
  map_mul' p q := by
    apply Subtype.ext
    apply Subtype.ext
    have hc : Commute (q.1 : G) (P.splitPartExp p.2.val.toAdd : G) :=
      (P.commute_splitPartExp (⟨q.1, q.1.property.1⟩ : P.leviSubgroup) p.2.val.toAdd).map
        P.leviSubgroup.subtype
    change (p.1 : G) * q.1 * (P.splitPartExp (p.2.val.toAdd + q.2.val.toAdd) : G) =
      ((p.1 : G) * P.splitPartExp p.2.val.toAdd) * ((q.1 : G) * P.splitPartExp q.2.val.toAdd)
    rw [P.splitPartExp_add, Subgroup.coe_mul]
    exact hc.mul_mul_mul_comm _ _
  continuous_toFun := by
    have hm : Continuous (fun p : P.zeroLeviSubgroup × P.splitPartSlice => (p.1 : G)) :=
      continuous_subtype_val.comp continuous_fst
    have hval : Continuous (Subtype.val : P.splitPartSlice → Multiplicative P.splitPart) :=
      continuous_subtype_val
    have hH : Continuous (fun p : P.zeroLeviSubgroup × P.splitPartSlice => p.2.val.toAdd) :=
      hval.comp continuous_snd
    exact ((hm.mul (continuous_subtype_val.comp
      (P.continuous_splitPartExp.comp hH))).subtype_mk _).subtype_mk _
  continuous_invFun :=
    (P.continuous_zeroLeviPart.comp P.continuous_leviSliceToLevi).prodMk
      ((P.continuous_splitCoord.comp P.continuous_leviSliceToLevi).subtype_mk _)

@[simp] theorem coe_leviSliceCoordinates (p : P.zeroLeviSubgroup × P.splitPartSlice) :
    ((P.leviSliceCoordinates p : R.zeroGroup) : G) =
      (p.1 : G) * (P.splitPartExp p.2.val.toAdd : G) :=
  rfl

@[simp] theorem leviSliceCoordinates_symm_fst (z : P.leviSlice) :
    (P.leviSliceCoordinates.symm z).1 = P.zeroLeviPart (P.leviSliceToLevi z) :=
  rfl

@[simp] theorem leviSliceCoordinates_symm_snd (z : P.leviSlice) :
    (P.leviSliceCoordinates.symm z).2.val.toAdd = P.splitCoord (P.leviSliceToLevi z) :=
  rfl

variable [MeasurableSpace P.zeroLevi.zeroGroup] [BorelSpace P.zeroLevi.zeroGroup]
  [MeasurableSpace P.zeroLeviSubgroup] [BorelSpace P.zeroLeviSubgroup]
  [MeasurableSpace P.splitPartSlice] [BorelSpace P.splitPartSlice]
  [MeasurableSpace P.leviSlice] [BorelSpace P.leviSlice]

/-- The product measure in Levi coordinates using the given measure on `⁰M`. -/
def leviSliceProductMeasure (μM : Measure P.zeroLevi.zeroGroup) (μA : Measure P.splitPartSlice) :
    Measure P.leviSlice :=
  ((μM.map P.zeroLeviZeroGroupEquiv).prod μA).map P.leviSliceCoordinates

theorem measurePreserving_leviSliceCoordinates
    (μM : Measure P.zeroLevi.zeroGroup) (μA : Measure P.splitPartSlice) [SFinite μA] :
    MeasurePreserving
      (fun p : P.zeroLevi.zeroGroup × P.splitPartSlice =>
        P.leviSliceCoordinates (P.zeroLeviZeroGroupEquiv p.1, p.2))
      (μM.prod μA) (P.leviSliceProductMeasure μM μA) := by
  let := R.secondCountableTopology
  let : SecondCountableTopology P.zeroLeviSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.zeroLeviSubgroup : Set G)
  let := P.secondCountableTopology_splitPartSlice
  have hM : Measurable P.zeroLeviZeroGroupEquiv := P.zeroLeviZeroGroupEquiv.continuous.measurable
  have hL : Measurable P.leviSliceCoordinates := P.leviSliceCoordinates.continuous.measurable
  have hprod : Measurable (Prod.map P.zeroLeviZeroGroupEquiv (id : P.splitPartSlice → _)) :=
    hM.prodMap measurable_id
  refine ⟨hL.comp hprod, ?_⟩
  change map (P.leviSliceCoordinates ∘ Prod.map P.zeroLeviZeroGroupEquiv id) (μM.prod μA) = _
  rw [← map_map hL hprod, ← map_prod_map μM μA hM measurable_id, map_id]
  rfl

theorem isHaarMeasure_leviSliceProductMeasure
    (μM : Measure P.zeroLevi.zeroGroup) (μA : Measure P.splitPartSlice)
    [IsHaarMeasure μM] [IsHaarMeasure μA] :
    IsHaarMeasure (P.leviSliceProductMeasure μM μA) := by
  let := R.secondCountableTopology
  let : SecondCountableTopology P.zeroLeviSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.zeroLeviSubgroup : Set G)
  let := P.locallyCompactSpace_splitPartSlice
  let := P.secondCountableTopology_splitPartSlice
  let : IsHaarMeasure (μM.map P.zeroLeviZeroGroupEquiv) :=
    P.zeroLeviZeroGroupEquiv.isHaarMeasure_map μM
  exact P.leviSliceCoordinates.isHaarMeasure_map _

end Langlands.RealReductive.ParabolicPair
