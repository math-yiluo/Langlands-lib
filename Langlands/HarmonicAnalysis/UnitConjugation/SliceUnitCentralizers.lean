import Langlands.HarmonicAnalysis.UnitConjugation.OrbitalDistribution

/-! # Inclusion of units and centralizers for an algebra slice -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Set _root_.Topology

universe u v

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]
  [TopologicalSpace A]

private def unitsInclusionHomeomorph (B : Subalgebra F A) :
    Bˣ ≃ₜ {g : Aˣ | (g : A) ∈ B ∧ (↑(g⁻¹) : A) ∈ B} where
  toFun g := ⟨Units.map B.val.toMonoidHom g, g.val.property, (g⁻¹ : Bˣ).val.property⟩
  invFun g :=
    { val := ⟨(g.val : A), g.property.1⟩
      inv := ⟨((g.val⁻¹ : Aˣ) : A), g.property.2⟩
      val_inv := Subtype.ext g.val.val_inv
      inv_val := Subtype.ext g.val.inv_val }
  left_inv _ := Units.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Units.ext rfl)
  continuous_toFun := (continuous_subtype_val.units_map B.val.toMonoidHom).subtype_mk _
  continuous_invFun := Units.continuous_iff.mpr
    ⟨(Units.continuous_val.comp continuous_subtype_val).subtype_mk _,
     (Units.continuous_coe_inv.comp continuous_subtype_val).subtype_mk _⟩

/-- The inclusion of the units of a closed subalgebra into the ambient unit group is a closed
embedding. The image consists of units whose two unit coordinates lie in the subalgebra. -/
theorem isClosedEmbedding_unitsMap (B : Subalgebra F A) (hB : IsClosed (B : Set A)) :
    IsClosedEmbedding (Units.map B.val.toMonoidHom : Bˣ → Aˣ) := by
  have h : IsClosed {g : Aˣ | (g : A) ∈ B ∧ (↑(g⁻¹) : A) ∈ B} :=
    (hB.preimage Units.continuous_val).inter (hB.preimage Units.continuous_coe_inv)
  exact h.isClosedEmbedding_subtypeVal.comp (unitsInclusionHomeomorph B).isClosedEmbedding

/-- When the ambient centralizer of a slice point lies in the slice algebra, the ambient
centralizer is continuously isomorphic to the centralizer in the units of the slice. -/
def sliceConjugationCentralizerEquiv (B : Subalgebra F A) (X : B)
    (h : ∀ g ∈ conjugationCentralizer X.val, (g : A) ∈ B) :
    conjugationCentralizer X ≃ₜ* conjugationCentralizer X.val := by
  let toAmbient (g : conjugationCentralizer X) : conjugationCentralizer X.val :=
    ⟨Units.map B.val.toMonoidHom g.val, (mem_conjugationCentralizer_iff _ _).mpr
      (congrArg Subtype.val ((mem_conjugationCentralizer_iff _ _).mp g.property))⟩
  let H := conjugationCentralizer X.val
  let j (g : H) : {g : Aˣ | (g : A) ∈ B ∧ (↑(g⁻¹) : A) ∈ B} :=
    ⟨g.val, h g.val g.property, h g.val⁻¹ (H.inv_mem g.property)⟩
  let toSlice (g : H) : conjugationCentralizer X :=
    ⟨(unitsInclusionHomeomorph B).symm (j g),
      (mem_conjugationCentralizer_iff _ _).mpr (Subtype.ext
        ((mem_conjugationCentralizer_iff _ _).mp g.property))⟩
  exact
    { toFun := toAmbient
      invFun := toSlice
      left_inv := fun _ => Subtype.ext (Units.ext (Subtype.ext rfl))
      right_inv := fun _ => Subtype.ext (Units.ext rfl)
      map_mul' := fun g h => Subtype.ext (map_mul (Units.map B.val.toMonoidHom) g.val h.val)
      continuous_toFun := ((continuous_subtype_val.units_map B.val.toMonoidHom).comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun := ((unitsInclusionHomeomorph B).symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _ }

@[simp] theorem sliceConjugationCentralizerEquiv_val (B : Subalgebra F A) (X : B)
    (h : ∀ g ∈ conjugationCentralizer X.val, (g : A) ∈ B) (g : conjugationCentralizer X) :
    (sliceConjugationCentralizerEquiv B X h g).val = Units.map B.val.toMonoidHom g.val := rfl

/-- The centralizer subgroup in the ambient group is the image of the slice centralizer. -/
theorem conjugationCentralizer_eq_map_unitsMap (B : Subalgebra F A) (X : B)
    (h : ∀ g ∈ conjugationCentralizer X.val, (g : A) ∈ B) :
    conjugationCentralizer X.val = (conjugationCentralizer X).map (Units.map B.val.toMonoidHom) := by
  ext g
  constructor
  · intro hg
    obtain ⟨w, hw⟩ := (sliceConjugationCentralizerEquiv B X h).surjective ⟨g, hg⟩
    exact ⟨w.val, w.property, congrArg Subtype.val hw⟩
  · rintro ⟨w, hw, rfl⟩
    exact (sliceConjugationCentralizerEquiv B X h ⟨w, hw⟩).property

/-- Closed subalgebra inclusions and slice centralizer comparison for descent. -/
def SliceUnitCentralizersStatement : Prop :=
  ∀ (F : Type u) [Field F] (A : Type v) [Ring A] [Algebra F A]
    [TopologicalSpace A] (B : Subalgebra F A), IsClosed (B : Set A) →
    IsClosedEmbedding (Units.map B.val.toMonoidHom : Bˣ → Aˣ) ∧
      ∀ X : B, (∀ g ∈ conjugationCentralizer X.val, (g : A) ∈ B) →
        conjugationCentralizer X.val = (conjugationCentralizer X).map (Units.map B.val.toMonoidHom)

theorem sliceUnitCentralizers : SliceUnitCentralizersStatement.{u, v} := by
  intro F _ A _ _ _ B hB
  exact ⟨isClosedEmbedding_unitsMap B hB, conjugationCentralizer_eq_map_unitsMap B⟩

end Langlands.HarmonicAnalysis.UnitConjugation
