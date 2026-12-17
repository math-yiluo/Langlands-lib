import Langlands.Endoscopy.Generic.Parameter

/-! # Semisimple representatives in the component quotient -/

namespace Langlands.Endoscopy.Generic
open Parameter

universe u s

/-- The dual group is Zariski closed relative to the ambient general
linear group in these matrix coordinates. -/
def MatrixLGroup.Algebraic {W : Type u} [Group W] (L : MatrixLGroup W) : Prop :=
  ∀ x : ComplexGL L.n, (∀ p : MvPolynomial (Fin L.n × Fin L.n) ℂ,
    (∀ y ∈ L.dual, MvPolynomial.eval (fun ij => y.val ij.1 ij.2) p = 0) →
      MvPolynomial.eval (fun ij => x.val ij.1 ij.2) p = 0) → x ∈ L.dual

/-- A component class can be represented by a semisimple element of
the parameter centralizer in the algebraic dual group. -/
def SemisimpleStatement : Prop :=
  ∀ {k : LocalKind} {W : Type u} [Group W] [TopologicalSpace W]
    (P : TemperedParameter k W) {S : Type s} [Group S]
    (C : P.Components S), P.L.Algebraic →
    ∀ a : S, ∃ x : P.centralizer, C.proj x = a ∧
      Module.End.IsSemisimple (Matrix.toLin' x.val.val)

end Langlands.Endoscopy.Generic
