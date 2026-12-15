import Langlands.Endoscopy.Packet.Comparison

/-! # Determinant kernel for the even orthogonal presentations -/

namespace Langlands.Endoscopy.Packet

universe u

/-- Inclusion identifies the connected quotient with the determinant kernel.
The determinant is onto exactly when an occurrence has odd dimension. -/
theorem evenComparison : EvenComparisonStatement.{u} := by
  classical
  intro ι _ F hz
  constructor
  · have hinj : Function.Injective (F.evenMap hz) := by
      rw [← LinearMap.ker_eq_bot, GoodFamily.evenMap, Submodule.ker_mapQ,
        Submodule.mkQ_map_self]
    have him : LinearMap.range (F.evenMap hz) = LinearMap.ker (F.evenDet hz) := by
      erw [GoodFamily.evenMap, Submodule.range_mapQ, Submodule.range_subtype,
        GoodFamily.evenDet, Submodule.ker_liftQ]
      rfl
    exact ⟨(LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ him), fun _ => rfl⟩
  · constructor
    · intro hsurj
      obtain ⟨y, hy⟩ := hsurj 1
      obtain ⟨x, rfl⟩ := F.centralRelations.mkQ_surjective y
      change F.det x = 1 at hy
      by_contra h
      have heven (i : ι) : (F.dim i : ZMod 2) = 0 := by
        by_contra hi
        exact h ⟨i, ZMod.natCast_ne_zero_iff_odd.mp hi⟩
      simp [GoodFamily.det, dimParity, heven] at hy
    · rintro ⟨i, hi⟩ a
      have hdet : F.det (e i) = 1 := by
        simp [GoodFamily.det, dimParity, e, Finset.sum_ite_eq', hi.natCast_zmod_two]
      refine ⟨F.centralRelations.mkQ (a • e i), ?_⟩
      change F.det (a • e i) = a
      rw [map_smul, hdet, smul_eq_mul, mul_one]

end Langlands.Endoscopy.Packet
