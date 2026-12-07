import Langlands.Representation.Archimedean.RealStandardHermitianDual
import Langlands.Representation.Archimedean.ComplexUnitaryStandardConjugation
import Langlands.Representation.Archimedean.UnitaryGenericPairRegularityStatement

/-!
# The Langlands parameter of an irreducible unitarizable `(𝔤𝔩_n(ℝ), O(n))`-module is Hermitian

If an irreducible admissible infinitesimally unitary `(𝔤𝔩_n(ℝ), O(n))`-module is the Langlands
quotient of the standard module of a list of real blocks with positive induced weights, the
list is stable up to order under the Hermitian dual of the blocks: `sgn^ε |·|^t ↦ sgn^ε |·|^{-t̄}`
and `D_m ⊗ |det|^t ↦ D_m ⊗ |det|^{-t̄}`. See the paired Markdown.
-/

noncomputable section

open scoped TensorProduct Matrix ComplexConjugate

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.LocalFactor.Archimedean

set_option backward.isDefEq.respectTransparency false

universe uV

/-- The Hermitian dual of a real block, with the weight of an induced block kept: the character
`sgn^ε |·|^t` of `GL_1(ℝ)` goes to `sgn^ε |·|^{-t̄}`, and the block of `GL_2(ℝ)` induced from
the character `(z/|z|)^m |z|^{2t}` of `ℂ^×` goes to the block induced from
`(z/|z|)^m |z|^{-2t̄}`. -/
def realHermitianBlock : RealBlock → RealBlock
  | .character d => realHermitianDualBlock (.character d)
  | .induced d => .induced (ComplexUnitary.hermitianData d)

/-- The Langlands parameter of an irreducible admissible unitarizable `(𝔤𝔩_n(ℝ), O(n))`-module
is stable under Hermitian duality: if `(ρ, π)` is irreducible, admissible and infinitesimally
unitary, and the `O(n)`-finite functions of the standard module of a list `ds` of real blocks of
total rank `n` in Langlands order, every induced block having positive weight, have a nonzero
intertwiner into `(ρ, π)`, then `ds` is a permutation of `ds.map realHermitianBlock`. -/
def RealUnitaryLanglandsParameterHermitianStatement : Prop :=
  ∀ (n : ℕ) (V : Type uV) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℝ) V)
    (π : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ds : List RealBlock)
    (A : kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n) →ₗ[ℂ] V),
    IsRealGKModule n ρ π → IsIrreducibleGKModule ρ π → IsAdmissibleGKModule ρ →
      IsRealUnitarizableGKModule n ρ π →
        realRank ds = n → IsRealLanglandsOrdered ds →
          (∀ d : ComplexCharacterData, RealBlock.induced d ∈ ds → 0 < d.weight) →
            A ≠ 0 → IsRealStandardIntertwiner n ρ π ds A →
              ds.Perm (ds.map realHermitianBlock)

end Langlands.Archimedean
