import Langlands.Stabilization.Descent.ParameterPlaces

/-! # Good reduction for norms and doubled norms -/

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global

namespace Input.Parameters

variable {F : Type} [Field F] [NumberField F] {v : FinitePlace F}

theorem LocalUnit.mul {x y : LocalBar v} (hx : LocalUnit v x) (hy : LocalUnit v y) :
    LocalUnit v (x * y) := by
  unfold LocalUnit at *
  rw [map_mul, hx, hy, one_mul]

theorem GoodRoot.of_norm {z w : LocalBar v} {b c : Prop} (hw : GoodRoot v w c)
    (hb : ¬ b) (h : z = w ∨ c ∧ z = w ^ 2) : GoodRoot v z b := by
  refine ⟨?_, ?_, fun h' => (hb h').elim⟩
  · rcases h with rfl | ⟨_, rfl⟩
    · exact hw.1
    · rw [sq]
      exact hw.1.mul hw.1
  · rcases h with rfl | ⟨hc, rfl⟩
    · exact hw.2.1
    · intro hne
      have hp : w ≠ 1 := fun h => hne (by rw [h, one_pow])
      have hm : w ≠ -1 := fun h => hne (by rw [h]; ring)
      rw [show w ^ 2 - 1 = (w - 1) * (w + 1) by ring]
      exact (hw.2.1 hp).mul (hw.2.2 hc hm)

end Input.Parameters

namespace System.Parameters

universe u

theorem parameterPlaces : ParameterPlacesStatement.{u} := by
  intro F _ _ V S P R h i j y hg v hv z b hz
  obtain ⟨hb, w, c, hw, hval⟩ := h i j y v hv z b hz
  exact (hg v hv w c hw).of_norm hb hval

end System.Parameters

end Langlands.Stabilization.Descent.GeometricCoefficients
