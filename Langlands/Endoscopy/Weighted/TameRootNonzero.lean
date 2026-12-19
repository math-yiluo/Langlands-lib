import Langlands.Endoscopy.Weighted.FieldComparison

/-! # Nonvanishing of the uniformizer and its chosen tame roots -/

namespace Langlands.Endoscopy.Weighted

open Henniart.Laumon

universe u v

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F}

theorem FieldFrame.uniformizer_ne_zero (A : FieldFrame k F) : A.uniformizer ≠ 0 :=
  (FML.ord_ne_top_iff F).mp (by rw [A.ord_uniformizer]; simp)

/-- The chosen roots of the uniformizer are nonzero. -/
theorem TameFrame.root_ne_zero (B : TameFrame A) (e : TameIndex (ringChar k)) : B.root e ≠ 0 := by
  intro h
  have := B.root_pow e
  rw [h, zero_pow e.property.1.ne'] at this
  exact A.uniformizer_ne_zero ((map_eq_zero_iff _ (algebraMap F _).injective).mp this.symm)

end Langlands.Endoscopy.Weighted
