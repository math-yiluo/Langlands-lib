# Comparing the sign cocycles at infinite places

At an infinite place $v$, the arithmetic component `tateInfinite` has value
one if either argument is the identity and value the idèle with sign $-1$
at the chosen place otherwise. In the latter case both arguments must be
the same nonidentity element. This module verifies `LocalComparison` for
these entries in the tower of Tate diagrams of Kaletha, *Global rigid inner
forms and multiplicities of discrete automorphic representations*, §3.1.

For the auxiliary entry on the lower local quotient, use the same rule
with the sign placed at the chosen **upper** place. If this entry is
nontrivial, surjectivity of the local projection gives a nonidentity
element upstairs. `infinite_range` then identifies the local image with
the stabilizer of the upper place. In fact its nonidentity element acts
as complex conjugation, and the stabilizer consists of the identity and
any automorphism acting as complex conjugation for that embedding.

The chosen place upstairs restricts to the chosen place downstairs
because both embeddings are obtained from the same lift (`realPlace_comap`).
Thus the included lower sign has value $-1$ exactly over the lower place.
The Galois group over the smaller field acts transitively on this fibre.
Applying `coordinate_product` gives `sign_product` on infinite coordinates,
and all finite coordinates are trivial. When the auxiliary entry is one,
the product formula follows directly.

For a nonidentity element $d$ of the upper local quotient, the kernel of
the projection is either $\{1,d\}$ if $d$ maps to the identity, or
$\{1\}$ otherwise. `sign_power` computes the corresponding power of the
sign, using $(-1)^2=1$. This yields exact equality with the pullback of
the auxiliary entry. `infinite_comparison` takes the constant identity
cochain for the coboundary, also covering trivial local quotients.
