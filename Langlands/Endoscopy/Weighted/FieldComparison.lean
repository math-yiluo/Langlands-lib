import Langlands.LocalField.ResidueNormalization
import Langlands.Galois.Local.SeparableInertiaDefinitions
import Langlands.Correspondence.Laumon.TameInertia
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Local fields with common residue coordinates and compatible tame roots -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open LocalGalois.Separable Henniart.Laumon

universe u v w

/-- Coordinates on the residue field and a uniformizer of the base field. -/
structure FieldFrame (k : Type v) [Field k] [Finite k] (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] where
  residue : LocalField.ResidueField F ≃+* k
  uniformizer : F
  ord_uniformizer : FML.ord F uniformizer = 1

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The cardinality of the actual residue field in these coordinates. -/
theorem FieldFrame.card (A : FieldFrame k F) : LocalField.residueCardinality F = Nat.card k :=
  Nat.card_congr A.residue.toEquiv

/-- Equality of residue cardinalities suffices for the base coordinates. -/
theorem nonempty_fieldFrame_iff : Nonempty (FieldFrame k F) ↔
    LocalField.residueCardinality F = Nat.card k := by
  refine ⟨fun ⟨A⟩ => A.card, fun h => ?_⟩
  let := Fintype.ofFinite (LocalField.ResidueField F)
  let := Fintype.ofFinite k
  refine ⟨⟨FiniteField.ringEquivOfCardEq ?_, LocalField.uniformizer F,
    LocalField.ord_uniformizer F⟩⟩
  simpa only [LocalField.residueCardinality, Nat.card_eq_fintype_card] using h

/-- The square-root discriminant depends only on the shared residue cardinality
and the valuation of the nonzero determinant. -/
theorem FieldFrame.sqrt_abs_eq (A : FieldFrame k F) {L : Type w} [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (B : FieldFrame k L) {x : F} {y : L} {n : ℤ}
    (hx : FML.ord F x = (n : WithTop ℤ)) (hy : FML.ord L y = (n : WithTop ℤ)) :
    Real.sqrt (LocalField.residueNormalizedAbsoluteValue F x) =
      Real.sqrt (LocalField.residueNormalizedAbsoluteValue L y) := by
  rw [LocalField.residueNormalizedAbsoluteValue_of_ord_eq F hx,
      LocalField.residueNormalizedAbsoluteValue_of_ord_eq L hy, A.card, B.card]

/-- Extra coordinates for the tame comparison inside the separable closure.
The residue map on the maximal unramified extension must extend the given one. -/
structure TameFrame (A : FieldFrame k F) where
  residue : IsLocalRing.ResidueField (fixedFieldIntegers F) ≃+* AlgebraicClosure k
  residue_base : ∀ x : LocalField.ResidueField F,
    residue (residueToFixedField F x) = algebraMap k (AlgebraicClosure k) (A.residue x)
  root : TameIndex (ringChar k) → SeparableClosure F
  root_pow : ∀ e, root e ^ e.val = algebraMap F (SeparableClosure F) A.uniformizer
  compatible : ∀ e m : TameIndex (ringChar k), e.val ∣ m.val → root m ^ (m.val / e.val) = root e

/-- The subfield generated over the maximal unramified extension by all the
chosen prime-to-residue-characteristic roots of the uniformizer. -/
def TameFrame.tameField {A : FieldFrame k F} (B : TameFrame A) :
    IntermediateField F (SeparableClosure F) :=
  inertiaFixedField F ⊔ IntermediateField.adjoin F (Set.range B.root)

/-- Existence of the extra coordinates for every choice at the base. -/
def TameFrameExistenceStatement : Prop :=
  ∀ {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (A : FieldFrame k F), Nonempty (TameFrame A)

end Langlands.Endoscopy.Weighted
