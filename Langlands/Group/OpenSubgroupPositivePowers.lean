import Langlands.GroupScheme.Rational.RealPointComponentsFinite

/-! # Positive powers in open subgroups of polynomial matrix groups -/

noncomputable section

namespace Langlands.Group.AlgebraicPolar

open Matrix
open Langlands.Group.AlgebraicMatrixPowers
open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type} [Fintype n] [DecidableEq n]

/-- The positive powers of any positive definite element of a polynomial matrix group
belong to every open subgroup of that group. -/
theorem positivePower_mem_openSubgroup (H : Subgroup (GL n 𝕜))
    (hH : IsPolynomiallyDefined H) (S : Subgroup H) (hS : IsOpen (S : Set H))
    (g : H) (hg : g.val.val.PosDef) (t : ℝ) :
    (⟨positivePower g.val hg t, positivePower_mem H hH g.val hg g.property t⟩ : H) ∈ S := by
  let p : ℝ → H := fun r => ⟨positivePower g.val hg r,
    positivePower_mem H hH g.val hg g.property r⟩
  have hp : Continuous p :=
    (continuous_positivePower g.val hg).subtype_mk _
  have hp0 : p 0 = 1 := Subtype.ext (positivePower_zero g.val hg)
  have hclopen : IsClopen (S : Set H) := ⟨S.isClosed_of_isOpen hS, hS⟩
  exact (isPreconnected_range hp).subset_isClopen hclopen
    ⟨1, ⟨0, hp0⟩, S.one_mem⟩ ⟨t, rfl⟩

end Langlands.Group.AlgebraicPolar
