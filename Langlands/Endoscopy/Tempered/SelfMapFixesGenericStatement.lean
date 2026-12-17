import Langlands.Endoscopy.Tempered.GenericCoefficientStatement
import Langlands.Endoscopy.GenericIntertwining.Models

/-! # The paired operator fixes the generic summand of normalized induction

AGIKMS §D.2 assumes that the operator paired with `u` acts by one on the
generic constituent of `I_P(π_{M,𝔴})`. For classical groups this follows
from Theorem 1.8.1(1) and the compatibility of the paired extension with the
Levi Whittaker functional. This file states the deduction for the operators
`w.selfMap (π b) (R b) (A b)` on normalized inductions `P.ind (π b)`, with
both inputs as explicit hypotheses at each inducing representation.
-/

namespace Langlands.Endoscopy.Tempered
open Whittaker GenericIntertwining

universe g v j s i

/-- Let `π b` be a family of representations of the Levi of `P`, `w` a Weyl
lift normalizing the Levi, `R b` operators from `P.ind (π b)` to
`P.ind (w.act (π b))`, and `A b` equivalences from `w.act (π b)` to `π b`.
Assume that wherever `P.ind (π b)` has nonzero `(U, χ)`-functionals, they form
a line. Assume also that there are such `Ω`, nonzero, and `Ωw` on
`P.ind (w.act (π b))` with `Ωw ∘ R b = Ω` (Theorem 1.8.1(1)) and
`Ω ∘ P.map (A b) = Ωw`. Then the extended operators fix every generic
summand of any irreducible splittings. -/
def SelfMapFixesGenericStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {J : Type j} {V : J → Type v}
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)]
    (P : Parabolic G) (w : Lift P P) (π : ∀ b, Representation ℂ P.M (V b))
    (R : ∀ b, (P.ind (π b)).IntertwiningMap (P.ind (w.act (π b))))
    (A : ∀ b, (w.act (π b)).Equiv (π b))
    (D : ∀ b, Splitting.{g, max g v, s, i} (P.ind (π b)))
    (U : Subgroup G) (χ : U →* ℂˣ),
    (∀ b, Nontrivial (functionals U χ (P.ind (π b))) →
      Module.finrank ℂ (functionals U χ (P.ind (π b))) = 1) →
    (∀ b, Nontrivial (functionals U χ (P.ind (π b))) →
      ∃ (Ω : functionals U χ (P.ind (π b))) (Ωw : functionals U χ (P.ind (w.act (π b)))),
        Ω ≠ 0 ∧ Ωw.val.comp (R b).toLinearMap = Ω.val ∧
          Ω.val.comp (P.map (A b)).toLinearMap = Ωw.val) →
    FixesGeneric (fun b => w.selfMap (π b) (R b) (A b)) D U χ

end Langlands.Endoscopy.Tempered
