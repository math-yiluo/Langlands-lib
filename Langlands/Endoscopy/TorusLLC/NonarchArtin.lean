import Langlands.Endoscopy.TorusLLC.NonarchReciprocity
import Langlands.Endoscopy.TorusLLC.OppositeConvention

/-! # The two canonical reciprocity families for a nonarchimedean local field -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

section Nonarchimedean

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- Reciprocity characterized by the geometric Artin symbols over every finite subextension. -/
def geometricReciprocity : Reciprocity (nonarchProjection F) :=
  (nonarchReciprocity F).1.exists.choose

theorem geometricReciprocity_spec : IsGeometricReciprocity F (geometricReciprocity F) :=
  (nonarchReciprocity F).1.exists.choose_spec

theorem geometricReciprocity_abelianization :
    IsWeilReciprocity (nonarchProjection F) (geometricReciprocity F) :=
  (nonarchReciprocity F).2 _ (geometricReciprocity_spec F)

theorem isGeometricReciprocity_iff (r : Reciprocity (nonarchProjection F)) :
    IsGeometricReciprocity F r ↔ r = geometricReciprocity F :=
  ⟨fun h => h.unique (geometricReciprocity_spec F), fun h => h.symm ▸ geometricReciprocity_spec F⟩

/-- Inverting the geometric reciprocity family gives the arithmetic normalization. -/
def arithmeticReciprocity : Reciprocity (nonarchProjection F) := (geometricReciprocity F).inv

theorem arithmeticReciprocity_apply (E : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F E] (w : weilSubgroup (nonarchProjection F) E) :
    arithmeticReciprocity F E w = (geometricReciprocity F E w)⁻¹ := rfl

theorem arithmeticReciprocity_abelianization :
    IsWeilReciprocity (nonarchProjection F) (arithmeticReciprocity F) :=
  (geometricReciprocity_abelianization F).inv

theorem isArithmeticReciprocity_iff (r : Reciprocity (nonarchProjection F)) :
    IsArithmeticReciprocity F r ↔ r = arithmeticReciprocity F := by
  rw [oppositeConvention.{0,0}.1 F r, isGeometricReciprocity_iff]
  constructor
  · intro h
    rw [arithmeticReciprocity, ← h, Reciprocity.inv_inv]
  · rintro rfl
    exact Reciprocity.inv_inv _

theorem arithmeticReciprocity_spec : IsArithmeticReciprocity F (arithmeticReciprocity F) :=
  (isArithmeticReciprocity_iff F _).2 rfl

end Nonarchimedean

open LocalClassField

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{0} p)

private local instance : CharZero K.Carrier := Algebra.charZero_of_charZero (Padic p) K.Carrier
private local instance : TopologicalSpace K.Carrier := K.canonicalTopologicalData.topology
private local instance : ValuativeRel K.Carrier := K.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField K.Carrier := K.canonicalTopologicalData.localField

/-- On the canonical p-adic realization the geometric family is the common-closure construction. -/
theorem geometricReciprocity_padic : geometricReciprocity K.Carrier = padicReciprocity K :=
  ((isGeometricReciprocity_iff K.Carrier _).1 (isGeometricReciprocity_padic K)).symm

theorem arithmeticReciprocity_padic : arithmeticReciprocity K.Carrier = (padicReciprocity K).inv :=
  congrArg Reciprocity.inv (geometricReciprocity_padic K)

end Langlands.Endoscopy.TorusLLC
