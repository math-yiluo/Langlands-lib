# Compact weights of a prescribed unitary product

The unitary product in AGIKMS, arXiv:2410.13504v3, Appendix E.3, has two
positive ranks, with an embedding character on each block. This module
converts the [prescribed angular weights](UnitaryPrescription.md) to the
[compact geometric datum](MixedUnitaryAlternant.md) and the ordered weights
needed for [coefficient extraction](CompactExtremalCoefficient.md). The
construction and gap estimate are internal consequences of these definitions.

## Block and total order

Write $a,b$ for the two ranks and $e,f$ for the doubled embedding weights.
`Datum.Profile.compactDatum` sorts each block of doubled standard weights
in decreasing order, using the permutation sorting its negatives increasingly.
Injectivity gives strict decrease. For rank $a$, the prescribed value of
$(-1)^{m_i}$ gives $m_i-(a-1)$ even. The two embedded signatures are
opposite, so raising $-1$ to $(a-1+e)-(b-1+f)$ gives $-1$ and this
difference is odd. These are the parity requirements of `MixedUnitary.Datum`.

After adding the block twists, `compactWeights` sorts the concatenation
again. `compactIndex` composes this final permutation with the splitting of
the index set into the two blocks and the two original sorting permutations.
`compact_weight` identifies the entry at each new position with `Profile.weight`
at the corresponding original index. The latter weight is injective by
`Profile.injective_weight`. This proves strict decrease and supplies the
permutation required by `MixedUnitary.Datum.Ordered` in `compact_ordered`.

## Uniform bound and the actual characters

For $n=a+b$ and $L=\texttt{clearingPower}(n)$, put
$B=2\,\#\texttt{Slot}(n,L)$, called `compactBound`. In particular $2B$ is
exactly `CompactExtremal.gap n L`. If `Profile.Gap t` holds and $t\ge B$,
any two different embedded weights differ in absolute value by more than
$2t$. After sorting, strict decrease fixes the sign, giving
`CompactExtremal.Separated` by `compact_separated`.

For any [single-field prescription](UnitarySingleField.md) at this bound,
`SphericalPrescription.compact` proves both order and separation at every
auxiliary real place. It also exhibits a bijection $e$ from ordered positions
to the global lines with
\[
  \mu_{e(i)}(\mathrm{archIn}_v(z))=(z/|z|)^{m_i}
  \qquad(z\in\mathbb C^\times).
\]
Here $m$ is `compactWeights` at $v$. The proof composes `compactIndex` with
the inverse of the within-block relabelling in `Characters.Fits` at $v$.
The permutation and the weights may vary with the place. This checks only
the arithmetic and combinatorial input to the compact calculation. The
existence of a prescription and the local character formulas are separate.
