# The ordinary Whittaker equation on a signed packet table

`Langlands.Endoscopy.Tempered.SignedTableActionStatement` gives a
conditional comparison on the table operators themselves. It applies to
either sign of a single general linear factor and more generally to a
signed permutation preserving the block labels. It uses the ordinary
equation in AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, Theorem 1.8.1(1), p. 27. In the exceptional
orthogonal case that theorem inserts a left translation. The comparison
here assumes the ordinary equation on the chosen lift.

## Inducing data

Let $x$ be tempered with `B.Presents x`, $p$ a presentation with
$p.t>0$, $y$ its residual key, and $z$ a word with signed permutation $w$
and residual element $s_0$. Use a paired, multiplicity-free residual
packet, ECR2 on smaller tempered keys of the residual index and a
representative $\epsilon$ as in `ResidualComponent`. Use
`ResidualSelection` for the residual Whittaker datum, including the
connected generic labeling and the comparison of full restrictions with
the selection. When $\epsilon\ne 1$, assume positive residual degree,
injectivity of the residual pairing and `DetectsOuterGeneric`.

For the general linear part, assume irreducible standard sources with
the given Whittaker data and `TemperedGLCoordinates` at the smaller
blocks. The twists $Y$ on the table factors descend from those sources.
Assume `SignedLifts` and the product transfer hypothesis
`F.ProductIdentity Y w s₀` for this word, including the determinant
compatibility and the residual sum of matched values. The character
$\eta$ on the inducing subgroup $A$ agrees on each of the indicated
general linear and residual unipotent subgroups with its chosen character.

Then $y$ and all general linear blocks have strictly smaller degree than
$x$. At each residual occurrence $b$ the actual extension is
$$
  B.\mathrm{sign}(y,b,s_0)\, (Y.\mathrm{signed}(w)\otimes 1).
$$
After multiplication on the left by the inducing representation at
$(1,\epsilon)$ it fixes every $(A,\eta)$-functional. This uses the
component pairing with the complete residual element, including the
case of an exterior representative.

## The action on sections

Fix a Whittaker datum $(U,\chi)$ on the ambient group. For each inducing
class $c$ with a nonzero functional on its induction, assume a
`GenericRealization` of the normalized operators and a lift $u$ obtained
by multiplying the original representative on the left by the Levi
element $(1,\epsilon)$. Write $\tau$ for the inducing representation
in that model and $T$ for the normalized operator of $u$ from the same
family and scalar. Assume a nonzero $(A,\eta)$-functional $\omega$
satisfying `TableEquationData` with these choices.

`TableEquationData` requires smoothness after projection to the Levi,
a closed parabolic and an open Jacquet cell with closed integration
subgroup and open character kernel. It uses continued Jacquet values
$\Lambda$ and $\Lambda_u$ on the inductions of $\tau$ and $u\tau$
from $\omega$ on this cell, with $\Lambda_u T=\Lambda$. Either the
Whittaker space of the induction of $\tau$ is a line and $\Lambda\ne0$,
or it is finite dimensional of dimension at most two and there is a
subgroup containing $U$, the parabolic and the long representative with
an exterior involution preserving $(U,\chi)$.

Under these conditions every $(U,\chi)$-functional on `R.ind p c` is
fixed by `R.selfMap p z c`. For any indexing of classes with repetitions
and any finite irreducible splittings, the same operators satisfy
`FixesGeneric`. This asserts the identity on each generic summand.

The comparison is derived from the normalization in §§1.6–1.8 and
§1.10 (pp. 21–27, 29–30), the factor calculation in Lemma 6.3.1
(pp. 106–107) and the generic-action step of Appendix D.2 (pp. 181–182).
The two-dimensional alternative uses independent evaluations on a cell
and its translate to compare the functionals. The product transfer,
realization and analytic equations are explicit inputs. The statement
does not establish existence of such data for every tempered parameter.
