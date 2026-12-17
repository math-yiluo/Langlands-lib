import Langlands.Endoscopy.Tempered.GenericCoefficientStatement

/-! # Fixing generic summands from a preserved Whittaker functional

In AGIKMS Appendix D.2 the operator paired with `u` on an induced
representation is assumed to act by one on its generic constituent. For
classical groups this is deduced from Theorem 1.8.1(1), which says that the
operator preserves the Jacquet functional. This file states the
linear-algebra step of that deduction: if the space of Whittaker functionals
is at most one-dimensional and the operator preserves a nonzero functional,
then the operator fixes every generic summand of each splitting.
-/

namespace Langlands.Endoscopy.Tempered
open Whittaker

universe g x v j i

/-- Let `R b` be a finite family of representations with equivariant
endomorphisms `T b` and finite irreducible splittings `D b`. Suppose every
`R b` that has a nonzero `(U, χ)`-functional has a one-dimensional space of
them, and `T b` preserves a nonzero one. Then every `T b` acts as the identity
on every generic summand of `D b`. -/
def FixesGenericOfWhittakerStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G]
    {J : Type j} {X : J → Type x} [∀ b, AddCommGroup (X b)]
    [∀ b, Module ℂ (X b)] {R : ∀ b, Representation ℂ G (X b)}
    (T : ∀ b, (R b).IntertwiningMap (R b)) (D : ∀ b, Splitting.{g, x, v, i} (R b))
    (U : Subgroup G) (χ : U →* ℂˣ),
    (∀ b, Nontrivial (functionals U χ (R b)) →
      Module.finrank ℂ (functionals U χ (R b)) = 1) →
    (∀ b, Nontrivial (functionals U χ (R b)) →
      ∃ Ω : functionals U χ (R b), Ω ≠ 0 ∧ Ω.val.comp (T b).toLinearMap = Ω.val) →
    FixesGeneric T D U χ

end Langlands.Endoscopy.Tempered
