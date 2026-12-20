import Langlands.Endoscopy.CoTempered.PairedDescent
import Langlands.Endoscopy.CoTempered.ExtensionDescentProof

/-! # The maximal arrow in paired coordinates: proof -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Langlands.Endoscopy.Classification PairedExtension GenericIntertwining MeasureTheory Parameter
open scoped TensorProduct

universe u v w i g r o a t h

/-- `PairedDescentStatement` follows from `ExtensionDescentStatement`, applied
to the standard projection, the residual projection, the Whittaker-normalized
operator and the GL extension. -/
theorem pairedDescent_of_extensionDescent
    (hE : ExtensionDescentStatement.{g,r,h,r,t,r,r}) :
    PairedDescentStatement.{u,v,w,i,g,r,o,a,t,h} := by
  intro W _ _ K K' B C D₀ x G _ D y hF k c hw M S hR hinj F e T _ _ q₀ A P Q w₂ V _ _ _ Y μ b
    hP hY hreg hRM
  obtain ⟨-, hmax, hpair⟩ := ((hF k hw).2 M S hR).1
  refine ⟨?_, ?_, ?_⟩
  · refine hE e Y μ b hP hY hreg hRM S.q.toLinearMap q₀ S.T.op.toLinearMap
      (D.gl y).extension.toLinearMap (fun v => S.chart v) ⟨?_⟩
    exact
      { slice := A.slice
        translatedSlice := A.translatedSlice
        value := A.value
        translatedValue := A.translatedValue
        left := fun f z => by rw [← A.eval]; exact A.left f z
        right := fun f z => by rw [← A.translatedEval]; exact A.right f z
        atOne := A.atOne
        atMaximal := fun f z => by rw [← A.eval, A.extension, hmax, A.translatedEval] }
  · intro f₁ f₂ h
    apply EquivLike.injective A.source
    apply hinj
    exact (A.normalized f₁).symm.trans ((congrArg A.target h).trans (A.normalized f₂))
  · intro f
    show A.source (e.atMaximal (F.maximal f)) = _
    rw [A.extension, A.normalized]
    apply Subtype.ext
    apply Subtype.ext
    funext z
    exact (hmax _ z).trans (hpair _ z).symm

/-- AGIKMS, Theorem 6.5.1, Step 5: the paired descent on the product Levi. -/
theorem pairedDescent : PairedDescentStatement.{u,v,w,i,g,r,o,a,t,h} :=
  pairedDescent_of_extensionDescent extensionDescent.{g,r,h,r,t,r,r}

end Langlands.Endoscopy.CoTempered.MainDiagram
