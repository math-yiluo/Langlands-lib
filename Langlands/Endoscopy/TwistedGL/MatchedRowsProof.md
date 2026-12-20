# Identifying the row projection after the twisted permutation

`Langlands.Endoscopy.TwistedGL.matchedRows` proves `MatchedRowsStatement`.
The relevant column of the diagram in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
is common to the right and middle rectangles in the proof of Theorem 3.4.2,
pp. 72–74. The weight spaces and their first ordering come from §3.3,
pp. 67–69, and the action on the refined Levi from §3.4, pp. 69–70.
The source is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

The lower vertical arrow in this column goes from the induction of
\(w(\tau_1\circ\theta)\) to that of \(w(\pi_\psi\circ\theta)\).
On p. 73 induction in stages identifies the corresponding map induced
from the Levi with a map on the flattened induction. The Lean theorem
compares two ways of indexing that map at zero outer shift. It applies
to arbitrary row intertwiners, with the numerical matching of the rows
as hypothesis. No choice of isomorphisms back to the original inducing
representations enters the comparison.

## Matching sizes and weights

Let \(i\) be a target row and \(j=\operatorname{rev}(\sigma^{-1}i)\)
the original row contributing to it. Denote the width at doubled exponent
\(a\) by \(m_i(a)\). `Strings.Matches` gives equality of the outer
shapes and \(m_j(-a)=m_i(a)\). Reflection of each string gives
\(m_j(-a)=m_j(a)\) by `Strings.width_neg`.
A doubled exponent belongs to the support precisely when its width is
positive. Indeed each occurrence contributes a positive dimension, and a
positive sum requires at least one occurrence. Thus the two supports agree.

Write \(L_i(k)\) for the decreasing enumeration of the support. Equal
supports give equal lengths and equal enumerations at corresponding
indices. Inside row \(j\), `Strings.levels_rev` gives
\(L_j(\operatorname{rev} k)=-L_j(k)=-L_i(k)\), where the length equality
identifies the two copies of \(k\). Hence the reversed size and the new
real exponent are respectively
\[
 m_j(L_j(\operatorname{rev} k))=m_i(L_i(k)),\qquad
 -L_j(\operatorname{rev} k)/2=L_i(k)/2.
\]
`Strings.matches_rows` uses `rows_ext` to turn these coordinate identities
into heterogeneous equalities of the refinements and the offset families.

## Transporting the maps

`pinnedRows` provides a unique family \(q^\theta\) satisfying the pinned
section formula. Take the inner blocks, outer blocks and maps of this
family at \(\sigma^{-1}i\) for each \(i\). The resulting data live over
the permuted reversed refinement. `transport_rows` eliminates the equalities
of the outer shape, refinement and offsets. The same data then witness
existence on the target. For any other realization in `IsMatchedRows`,
uniqueness identifies its pinned witness with \(q^\theta\). Eliminating
the equalities of the two block families and then of the maps identifies
all the corresponding `fromRows` data. In particular the three implications
from `pinnedRows` for temperedness, unitarizable irreducible quotients and
surjectivity pass separately to the target by taking index \(\sigma^{-1}i\).

## Comparing the two projections

`fromPermutedRows_heq` works for any permutation of rows. Let \(E\)
be `refinementSourceEquiv` for the permuted data and \(E'\) be
`refinementTargetEquiv` for the original data and this permutation.
Their common source is the induction of the permuted rows, since
permuting the zero outer parameter leaves it zero. Their targets use,
respectively, the flattening of the permuted data and the refined
permutation of the flattened data. The shape, blocks and parameter
agree by `permutedShape_flatten`, `permutedFlatten_family_heq` and
`permutedFlatten_parameter_heq`.

For every section \(f\), `refinementTargetEquiv_eq_inducedCast` gives
\(E'f\) as the cast of \(Ef\) along these three identifications.
`inducedCast_heq` expresses this as heterogeneous equality. After eliminating
the identifications, `comp_symm_heq` applies extensionality to the
equivalences. For the common induced block map \(r\) this yields
\[
 r\circ (E')^{-1}=r\circ E^{-1}.
\]
These are `fromPermutedRows` and `fromRows` for the permuted family.
Applying this result to the pinned rows and then using `transport_rows`
gives equality with `fromRows` for the matched family. The two flattening
identities give the block and parameter clauses of `MatchedProjections`
by the same transport. Uniqueness of the pinned family makes the map
equality valid for every pinned witness, independently of the three
representation and surjectivity hypotheses.
