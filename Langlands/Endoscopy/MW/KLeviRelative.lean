import Langlands.Endoscopy.MW.KLeviDescent

/-! # Relative comparisons of supported Levi components -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW

namespace KLeviSpace.Comparison
variable {K : KSpace} {L : KLeviSpace K} {b i j : L.support}

/-- Compatibility of the ambient correction, the restricted group and space maps,
and the projected cocycles in the triangle with common target `b`. -/
def Relative (C : L.Comparison b i) (D : L.Comparison b j) (E : L.Comparison i j) : Prop :=
  C.g * (K.frame.ψ b.val i.val).toFun (𝟙 _) E.g = D.g ∧
  (∀ (T : RealTest) (a : T ⟶ barSpec ℝ) (x : T ⟶ (L.part j).M.X),
    C.e.toFun a (E.e.toFun a x) = D.e.toFun a x) ∧
  C.e.toFun (𝟙 _) E.s * C.s = D.s ∧
  ∀ (p q : Gamma → L.Geo b) (r : Gamma → L.Geo i),
    C.Descent p → D.Descent q → E.Descent r →
    ∀ σ, C.e.toFun (𝟙 _) (r σ) * p σ = q σ

end KLeviSpace.Comparison

/-- Comparisons through one base remain restrictions of ambient comparisons. -/
def KLeviRelativeStatement : Prop :=
  ∀ (K : KSpace) (L : KLeviSpace K) (b i j : L.support)
    (C : L.Comparison b i) (D : L.Comparison b j),
    ∃ E : L.Comparison i j, C.Relative D E

end Langlands.Endoscopy.MW
