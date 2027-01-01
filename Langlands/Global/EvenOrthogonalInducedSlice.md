# Normalized Levi restrictions for the even special orthogonal group

In `Langlands.Global.EvenOrthogonalGroupScheme`, let `G = evenSO K m d` over a
number field `K`. Fix cuts `c` of `m` and `he : IsChamberWeight K m d True c e`.
Write `P` for the chamber parabolic of `e`, `N` for its radical and `A` for the
adele ring. The residual group is `G₋ = evenSO K (m - c.last) d`.

## Pointwise condition

`chamberLeviPoint he` sends adelic general linear blocks `g k` of sizes
`c.width k` and a point `h` of `G₋(A)` into `P(A)` by `adelicLeviHom K m d c`
followed by the Levi inclusion. Denote the result by `z` and its image in
`G(A)` by `j(z)`. The predicate `IsInducedFromSlices` requires left
`N(A)`-invariance of the function `φ` on `G(A)`. It also requires that for
each `x ∈ G(A)` there be a finite sum satisfying

`φ(j(z) x) = δ_P(z)^{1/2} ∑ α, (∏ k, f α k [g k]) · fm α [h]`

for all `g, h`. The half modulus is `parameterPower` at `halfModulusParameter`.
The brackets denote classes in the positive-central rational quotients
specified by the commutative group schemes and maps `TGL k, iGL k` and
`Tm, im`. The functions `f α k` and `fm α` are continuous on those quotients
and agree almost everywhere with classes in the given subspaces `PiGL k`
and `Pm` of `QuotientL2`. The measures are the pushforwards of the norm-one
quotient measures along `normOneToPositiveQuotient`.

## Automorphic interpretation

This is the scalar form of normalized induction at parameter zero used for
the global Levi in Arthur, *The endoscopic classification of representations:
orthogonal and symplectic groups*, §2.3, pp. 83–86, especially the induced
representations after Lemma 2.3.3 on p. 84. The cuspidal general linear
summands of Lemma 2.3.3 enter through their images in the ambient square
integrable spaces. The residual discrete summand of Lemma 2.3.2 enters directly.
The finite sum realizes the algebraic tensor product of the continuously
represented classes in these spaces.

In this interpretation the central maps are from split tori, character
restriction is injective with finite-index image and the norm-one Haar
measures are right invariant. The invariant quotient measures have full
support by `haarQuotientMeasureRightInvariant` and
`haarQuotientMeasure_isOpenPosMeasure`, so each continuous representative
is unique by `haarContinuousL2ToLp_injective`. The pointwise test itself
requires neither those measure hypotheses nor smoothness or compact
finiteness of `φ`.
