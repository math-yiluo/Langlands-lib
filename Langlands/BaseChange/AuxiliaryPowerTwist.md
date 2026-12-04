# Characters prescribed on `N`-th powers

The construction of the inducing characters in Henniart–Herb, *Automorphic
induction for GL(n)*, Appendix A.1 (printed pp. 185–186), as arranged in the
Library statement
`Langlands.BaseChange.CyclicInductionAuxiliaryMatchingStatement`, twists by
`λ ∘ det`. On scalars `z` this contributes `λ(z^N)`, so `λ` must be
prescribed on `N`-th powers. This module shows that such a `λ` exists. The
proof is internal and uses Library results on principal unit levels.

## Statement

`exists_powerTwist`: let `K` be a nonarchimedean local field, `N` a natural
number with `N ≠ 0` in `K`, and `U` an open subgroup of `Kˣ` on which
`z ↦ z^N` is injective. For every homomorphism `δ : U → Circle` with open
kernel there is a homomorphism `λ : Kˣ → Circle` with open kernel such that
`λ(z^N) = δ(z)` for all `z ∈ U`.

## Proof

The `N`-th power map is an isomorphism from `U` onto its image `P`, so
`δ` defines a character of `P`. It extends to `Kˣ` by
`Plancherel.exists_circle_character_extension`. For the kernel, let `W` be
the image of `ker δ` under the inclusion `U ↪ Kˣ`. Since `U` is open in `Kˣ`
and `ker δ` is open in `U`, `W` is an open subgroup of `Kˣ`, so it contains
a unit level `U_b` (`KTheory.MooreSymbol.exists_unitLevel_subset_of_mem_nhds`).
Since `N ≠ 0` in `K`, the local power lemma
`KTheory.MooreSymbol.exists_unitLevel_subset_pow` gives a unit level `U_M`
contained in the set of `N`-th powers of elements of `U_b`. For `w ∈ U_b ⊆ W`,
`w` lies in `ker δ`, so `λ(w^N) = δ(w) = 1`. Hence `λ` is trivial on `U_M`,
which is open (`KTheory.MooreSymbol.unitLevel_mem_nhds`), and the kernel of
`λ` is open.
