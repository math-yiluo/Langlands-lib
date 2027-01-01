# The map from one cut term to the terminal quotient

For a GL cut complex \(Z\) and a block shape \(B\), write \(s\) for
`B.cuts` and \(m=|s|=\operatorname{length}(B)-1\). The intertwiner
`GLComplex.termProjection` is the composite
\[
 C(s) \xrightarrow{\iota_s} C^m \xrightarrow{q_m} Z.\mathrm{last}(m),
\]
where \(C\) denotes the cut diagram of the representation of \(Z\).
Here `insertTerm` includes the indicated coordinate and `projection`
takes the quotient by incoming boundaries. In degree zero the projection
is the identity. This construction singles out the first two maps applied
to a vector in the comparison of `GLComplex.compare_reversed`.

## Representing classes by one term

Suppose \(n>0\), `Z.Supported B` and all the blocks of \(B\) have equal
size. Then `GLComplex.termProjection_surjective_of_uniform` gives a lift
of every quotient class to \(C(s)\). First lift through the projection by
`GLComplex.resolves`. The result lifts through the coordinate inclusion
by `GLComplex.insertTerm_surjective_of_uniform` in `UniformTopCut`.

## Individual incoming maps

`GLComplex.termProjection_eq_gen` identifies the composite with the
generator at \(s\) in `ActualCutComplex.terminalPresentation`. The two
projections agree by the degree-zero and successor definitions of the
quotient. The generator formula `Presentation.gen_single` then gives
the identification on a vector supported at \(s\).

Assume just that every other term of degree \(m\) is zero. For each
\(i\in s\), `GLComplex.projection_insertTerm_map_erase` says that the
map from \(C(s\setminus\{i\})\) to \(C(s)\) followed by the composite
above is zero. The argument applies to any presentation of a finite
ordered cut diagram. Apply `Presentation.relation` to a vector at
\(s\setminus\{i\}\). The resulting sum runs over ways of inserting one
cut. Every insertion except \(i\) gives a set of size \(m\) still missing
\(i\), so its term vanishes by hypothesis. The remaining summand has
coefficient a power of \(-1\), which can be cancelled. Reinserting \(i\)
recovers \(s\) and the indicated incoming map. In degree zero there is
no \(i\) to consider.
