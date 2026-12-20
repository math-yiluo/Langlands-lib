import Langlands.Endoscopy.CoTempered.ExtensionDescent
import Langlands.Endoscopy.CoTempered.ReorderNaturalityProof

/-! # Naturality of the extension through reordering and the quotient -/

namespace Langlands.Endoscopy.CoTempered.MainDiagram

universe g r v s t u z

/-- The identification intertwines both steps of the vertical map. -/
theorem extensionDescent : ExtensionDescentStatement.{g,r,v,s,t,u,z} := by
  intro G _ _ _ _ F e P Q w V _ _ _ Y μ b hclosed hconv hreg hmodels
    S _ _ T _ _ U _ _ Z _ _ q q₀ A a hdesc hquot
  obtain ⟨R⟩ := hmodels
  obtain ⟨D⟩ := hquot
  constructor
  · intro f
    have hinj : Function.Injective R.target := R.target.toLinearEquiv.injective
    apply hinj
    rw [R.atOne, R.right, R.left, R.atTwo]
    exact reorderNaturality Y μ b hclosed hconv hreg (R.translatedSource f)
  · intro f
    apply Subtype.ext
    apply Subtype.ext
    funext x
    apply D.value.injective
    have h : a.comp q = q.comp A := LinearMap.ext hdesc
    rw [D.atMaximal, D.right, D.left, D.atOne, TensorProduct.map_map,
      TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id, h]

end Langlands.Endoscopy.CoTempered.MainDiagram
