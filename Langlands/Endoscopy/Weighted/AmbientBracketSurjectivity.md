# Positive-weight bracket preimages from a nonnegative centralizer

`Langlands.Endoscopy.Weighted.AmbientBracketSurjectivity` states
`GradedNilpotent.AmbientBracketSurjectivityStatement`. The module gives no proof.

Let `k` be a field and `G` an affine connected reductive group over `k`. Assume
`WaldspurgerGood N (ringChar k)` and that the split rank of `G` over an algebraic
closure of `k` is at most `N`. For a `k`-cocharacter `ν` of `G`, write `𝔤(w)` for
`weightSpace ν (Gm.powerHom _ w)` in `𝔤 = Lie(G)(k)`. These are the weights of the
algebraic action, even over a finite field.

Suppose `X ∈ 𝔤(2)` and `⁅c, X⁆ = 0` implies `c = 0` for every `c ∈ 𝔤(w)` with
`w < 0`. For every integer `i ≥ 1` and every `y ∈ 𝔤(i + 2)`, the conclusion asks
for `z ∈ 𝔤` with `⁅z, X⁆ = y`. The witness has no prescribed weight or tame grade.
Bracketing with `X` raises the weight by two, so the component of `z` of weight
`i` also works. In the setting of a tame grading, `grade_bracket_lift` in
`Langlands.Endoscopy.Weighted.GradeBracketLift` uses precisely such an ambient
preimage when `X` and `y` have the same grade and `ν` comes from the connected
fixed group.

## Derivation and scope

Jantzen, *Nilpotent Orbits in Representation Theory*, Lemma 5.7, pp. 52–53,
relates `[𝔤(d − 2), X] = 𝔤(d)` to the vanishing of the centralizer in weight `−d`
under a nondegenerate symmetric `G`-invariant form. Proposition 5.8, p. 53,
gives the negative-weight vanishing for an associated cocharacter of a nilpotent
under the assumptions of good characteristic and simply connected derived group.
Here the vanishing is an explicit hypothesis, so no choice of an associated
cocharacter enters the statement.

For `d = i + 2 ≥ 3`, the duality argument only needs a symmetric bracket-invariant
form pairing opposite nonzero weights perfectly. Indeed, if `c ∈ 𝔤(−d)` annihilates
`[𝔤(i), X]`, then `⁅X, c⁆ ∈ 𝔤(−i)` annihilates `𝔤(i)`, so `⁅X, c⁆ = 0`. Thus `c = 0`,
which forces the image to be all of `𝔤(d)` by finite-dimensional duality. Obtaining
such a form under the stated rank and prime bounds is a separate mathematical step.

For comparison, McNinch, *Nilpotent orbits over ground fields of good characteristic*,
p. 16, Proposition 34, formula (5.1), gives surjectivity from the positive weights
onto the weights at least three in the associated-cocharacter setting. His map
uses `⁅X, z⁆`, whose image equals that of `⁅z, X⁆` by negating `z`.

* `jantzen-2004-nilpotent-orbits-lie-theory`, PDF pp. 63–64, SHA-256
  `2b8f3570af54070c176c0eb16cfe6767b613032deb2d3dec0c4f5c8c303c1ff3`.
* `mcninch-2004-nilpotent-orbits-ground-fields-v2`, PDF p. 16, SHA-256
  `c279a67c0ae4397a88fbf84fd8bf6c07a6e7e6d92fbea33e2bcf16cea1d08670`.
