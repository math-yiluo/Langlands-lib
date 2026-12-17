import Langlands.Endoscopy.Generic.Parameter

/-! # Factoring the parameter through the endoscopic extension -/

namespace Langlands.Endoscopy.Generic
open Parameter

universe u

/-- The image of the parameter together with the connected centralizer
of `x` gives an endoscopic extension over Weil with the original matrix
coordinate of the parameter. -/
def FactorizationStatement : Prop :=
  ∀ {k : LocalKind} {W : Type u} [Group W] [TopologicalSpace W]
    (P : TemperedParameter k W) (x : P.centralizer),
    Module.End.IsSemisimple (Matrix.toLin' x.val.val) →
    ∃ D : P.Factorization x, Set.range D.ξ =
      {g | ∃ a : LSource k W, ∃ y : P.L.dual, y.val ∈ P.endoscopicDual x ∧
        g = P.L.includeDual y * P.parameter a}

end Langlands.Endoscopy.Generic
