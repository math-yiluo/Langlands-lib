# The two torus classes above a dihedral class

`DihedralFibreStatement` supplies the `SoleFibre` condition used by
`DihedralComparisonStatement` and `DihedralWeightsStatement` when the
relevant torus characters have Galois realizations. In Arthur, *The
Endoscopic Classification of Representations*, §3.3, p. 143,
(3.3.9)–(3.3.10), use the identity quotient and subtract the stable split
summand. For the split type (a) computation in Labesse and Langlands,
*L-indistinguishability for SL(2)*, pp. 766, 773–775, Proposition 6.7,
the proper contribution at the class in question comes from a single
torus and two inverse characters. The criterion below is a deduction
using Frobenius density. It concerns which terms occur, leaving the
coefficient $1/4$ and the comparison of their values to `DihedralComparison`.

## Coordinates and characters

Fix a `Dihedral.Pair` at $c$ and a finite level $S$ at which its datum
$e$ is active. In `QuadraticCoordinates`, the active data are labelled
injectively by quadratic fields $E_d$ inside the chosen algebraic closure
of $F$, with $E_e$ the field of the pair. Write $H_d$ for the subgroup
fixing $E_d$ and $g_v$ for `globalGeometricFrobenius` at a finite place
$v$. Use a coordinate $z$ on the local torus classes and a common
adjoint trace coordinate on the ambient classes. For each active datum,
away from a finite set, the torus coordinate is injective and the actual
unramified matching relation takes a pair of classes to coordinates
satisfying
$$
  \operatorname{AdTr}_v=\begin{cases}
  1+z+z^{-1} & g_v\in H_d,\\
  -1 & g_v\notin H_d.
  \end{cases}
$$
These are hypotheses on the coordinates. The split expression uses the
two inverse root values and the fixed Cartan direction. In the other
coset the root lines are exchanged and the Cartan direction changes sign.

Take a Hausdorff topological field of coefficients $K$ (only continuity
of the ring operations is required) with a field embedding $\iota$ into
$\mathbb C$. No continuity of $\iota$ is required. `CharacterOn` uses a
continuous map to $K^\times$ that is multiplicative on $H_d$, is extended
by one outside it and is inverted on $H_d$ by conjugation from the other
coset. `Reads` requires $z_v=\iota(\chi(g_v))$ almost everywhere for
every representative of the torus class. In particular the chosen torus
coordinate is one on represented inert classes. Assume the first and
second classes of the pair are read by $\chi$ and $\chi^{-1}$.

## Support

The character differs from its inverse. Every character reading an
active class related to $c$ belongs to the same datum $e$ and equals
$\chi$ or $\chi^{-1}$ globally. Thus for any family $T$ of lower class
forms, if every active class above $c$ on which the class form is nonzero
has such a realization, `Pair.SoleFibre` holds. Either of the two
allowed forms can vanish. The assertion neither constructs these
realizations nor requires a multiplicity or endoscopic character formula.
