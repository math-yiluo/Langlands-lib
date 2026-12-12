import Langlands.Algebra.BaseChangeCentralizerUnits
import Langlands.Global.AdelicGroupLocalPoints
import Langlands.Shimura.Unitary.Involution
import Mathlib.FieldTheory.Separable

/-! # Local conjugacy to a regular rational algebra unit -/

open Langlands.Global Langlands.Shimura
open scoped Polynomial TensorProduct

namespace Langlands.CentralSimple

/-- Local unit conjugacy to a rational element with a separable annihilator and
commutative centralizer implies adelic unit conjugacy. The algebra is supplied
with a full matrix chart over a number field extension. -/
def AdelicRegularUnitConjugacy (F A : Type) [Field F] [NumberField F]
    [Ring A] [Algebra F A] [FiniteDimensional F A] : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (n : ℕ)
    (_ : E ⊗[F] A ≃ₐ[E] Matrix (Fin n) (Fin n) E)
    (a : Aˣ) (z : (Adeles F ⊗[F] A)ˣ) (p : F[X]),
    p.Separable → Polynomial.aeval (a : A) p = 0 →
    (∀ b c : A, Commute (a : A) b → Commute (a : A) c → Commute b c) →
    (∀ v : Place F,
      let j := (AlgebraInvolution.changeCoefficients (A := A) (adeleProjection F v)).toMonoidHom
      IsConj (Units.map j (extendUnit (Adeles F) a)) (Units.map j z)) →
    IsConj (extendUnit (Adeles F) a) z

end Langlands.CentralSimple
