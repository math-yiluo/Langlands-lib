import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Extension of the geometric ground field in the normalized unit quotient -/

universe u

open scoped TensorProduct

namespace Langlands.Ngo.LinearSpringer

/-- For an order over the geometric disc whose maximal ideals are principal,
the classes of Laurent units modulo integral units descend along any extension
of the coefficient field. -/
def BranchExtensionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [Algebra (PowerSeries k) B]
    [Module.Finite (PowerSeries k) B] [Module.Free (PowerSeries k) B],
    (∀ M : Ideal B, M.IsMaximal → ∃ p : B, M = Ideal.span {p}) →
    ∀ (L : Type u) [Field L] [Algebra k L],
      let O := PowerSeries k
      let ι : PowerSeries L →ₐ[O] LaurentSeries L :=
        { __ := algebraMap (PowerSeries L) (LaurentSeries L)
          commutes' := fun _ => rfl }
      Nonempty (LaurentSeries k →ₐ[O] LaurentSeries L) ∧
      ∀ (f : LaurentSeries k →ₐ[O] LaurentSeries L)
        (x : (B ⊗[O] LaurentSeries L)ˣ),
        ∃ (y : (B ⊗[O] LaurentSeries k)ˣ) (z : (B ⊗[O] PowerSeries L)ˣ),
          x.val = Algebra.TensorProduct.map (AlgHom.id O B) f y.val *
            Algebra.TensorProduct.map (AlgHom.id O B) ι z.val

end Langlands.Ngo.LinearSpringer
