import Langlands.Endoscopy.Nonstandard.DualCenterCoefficient
import Langlands.Endoscopy.Nonstandard.DualCenterKernelProof
import Langlands.Endoscopy.Nonstandard.DualCenterCoefficientProof

/-! # The fixed dual center for an exchanged pair of simple coroots -/

namespace Langlands.Endoscopy.Nonstandard.DualCenterData.Swap

/-- The exchanged pair contributes a single factor of `2 / 3` for either clearing. -/
theorem test : TestStatement := by
  classical
  -- Keep the subtype enumeration used in `rank` and the orbit products.
  let : Fintype ↥(data.leviᶜ) := inferInstance
  let : Unique ↥(data.leviᶜ) := {
    default := ⟨true, by simp [data]⟩
    uniq := by
      rintro ⟨_ | _, h⟩
      · simp [data] at h
      · rfl }
  have hc := coefficient data three
  exact ⟨Fintype.card_unique,
    (kernel data three).2.2.trans (Fintype.prod_unique _),
    (kernel data six).2.2.trans (Fintype.prod_unique _),
    hc.1.trans (Fintype.prod_unique _), (hc.2 six).symm⟩

end Langlands.Endoscopy.Nonstandard.DualCenterData.Swap
