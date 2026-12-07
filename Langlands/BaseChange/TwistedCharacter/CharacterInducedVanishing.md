# Character-twisted trace vanishing for compact-quotient smooth induction

`Langlands.BaseChange.twistedDistribution_smoothInduced_eq_zero_of_characterTwist` concerns
a subgroup `P` of a totally disconnected locally compact Hausdorff group `G` with compact
left quotient `P \ G`. Let `ρ` be a representation of `P` whose smooth induction is
admissible. Let `χ : G →* ℂˣ` have open kernel and let `B` be an endomorphism on the space
of `ρ`. Suppose `A` acts on the induced sections by `(A s)(x) = χ(x) • B(s(x))`. For a
left-invariant Borel measure `μ` finite on compact sets, the trace of `Ind(f) ∘ A` is zero
if the Schwartz–Bruhat function `f` vanishes on `x⁻¹ y x` for every `x ∈ G` and `y ∈ P`.

## Proof

Choose a compact open subgroup for the bi-invariance of `f` and intersect it with the
open kernel of `χ` to obtain `K`. The formula for `A` makes it preserve `K`-fixed
sections. The integrated action of `f` has image in the finite-dimensional fixed space,
so `FiniteRankEnd.trace_eq_subspace` reduces the trace to that space.

Compactness of `P \ G` gives finitely many double cosets `P x K`.
`Induction.fixedEvaluationEquiv` uses evaluation at their representatives to express the
fixed space as a product of fixed-vector spaces for `ρ`. A vector placed in the
coordinate for `x` corresponds to a section supported in `P x K`. In the finite sampling
formula for the integrated action, a sample `g` can contribute to the `x` coordinate
of `Ind(f) ∘ A` only if `xg ∈ P x K`. Then `g = x⁻¹ y x k` for `y ∈ P` and `k ∈ K`,
so right `K`-invariance and the hypothesis give `f(g) = 0`. The diagonal blocks vanish,
and the trace is the sum of their traces.

This is the character-twisted analogue of the fixed-vector argument in
`TwistedCharacter.InducedVanishing`, using the section action from
`TwistedCharacter.CharacterInducedTrace`. For block parabolics of general linear groups,
it gives the trace vanishing used in the elliptic-support argument corresponding to
Henniart–Herb (1995), §4.6, Lemma 2. [Automorphism-twisted argument](InducedVanishing.md)
