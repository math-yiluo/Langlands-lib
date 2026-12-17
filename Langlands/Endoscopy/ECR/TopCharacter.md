# Twisted characters at a prescribed top rank

`SymmetricBlocks.totalCharacter` places the twisted character of a
finite-length extension in the direct sum over all ranks with a Haar
measure in each rank. `simpleCharacter` specializes this construction to
an admissible irreducible. `totalCharacter_ne_zero` uses nonvanishing
of an irreducible twisted trace and injectivity of the rank inclusion.

Let $d>0$ be the size of the outside test. For a source of rank $n$,
`totalCharacter_vanish` proves vanishing at order $k$ if the corresponding
ordinary power has length zero in every rank $j$ satisfying $n=j+2dk$.
If $n<2dk$, the direct sum formula already gives zero. Otherwise the
only possible rank component vanishes by `higherDerivative_of_length_zero`.

Suppose $n=m+2dk$ and that one irreducible in rank $m$ has multiplicity
equal to the whole ordinary length. Given an extension of that
irreducible, `totalCharacter_scalar` proves that the divided twisted
derivative is a unique rational multiple of its twisted character.
Existence follows from `higherDerivative_scalar` and the inclusion formula.
Uniqueness follows from nonvanishing of the target character, including
when the coefficient is zero. At order one `totalCharacter_sign` uses
the stronger hypothesis that the ordinary derivative equals the simple
class and obtains a sign by `derivative_of_ordinary_simple`.

These are derived forms of the twisted character calculations preceding
Lemma C.3.1 and in the order-one case of Corollary C.4.2 of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3. The ordinary
multiplicity hypotheses are explicit. The target extension is arbitrary.
