# The action of the special fixer on positions

`Chart.linearWeyl_factors` gives the two linear assertions used in
`Chart.lifts_of_factors`. Assume the chart realizes the transport, its
geometric torus contains the maximal split torus, and each rational
normalizer acts on the rational split torus as a representative fixing the
base position \(v_0\) in the reflection group. Then every linear Weyl
motion about \(v_0\) is carried by a rational normalizer on all positions.
Conversely, every normalizer fixing \(v_0\) carries such a motion.

The main calculation concerns a geometric Lie vector \(X\) of split weight
given by the restriction of \(\chi\). Let \(\ell\) be a rational direction
agreeing with \(v-v_0\) on all chart roots. The proof shows

\[
  \operatorname{splitBound}(v,d,X)
  \quad\Longleftrightarrow\quad
  \operatorname{splitBound}(v_0,d-\ell(\chi),X).
\]

Indeed, the split torus acts diagonally in the chart expansion. A nonzero
root coordinate forces that root and \(\chi\) to have the same character
values on geometric points. They therefore have the same value on
\(\ell\), as one sees by clearing denominators with
`Realizes.exists_multiple_restrict` and comparing powers on the infinite
field. A nonzero toral coordinate similarly forces \(\ell(\chi)=0\).
These identities give the formula coordinate by coordinate.

Suppose \(n\) fixes \(v_0\) and acts on restricted characters by \(w\).
Conjugation carries a weight vector to one of weight given by the restriction
of \(w\chi\). Transporting \(\ell\) by the dual Weyl action leaves its value
on the corresponding weight unchanged. Thus preservation of bounds at
\(v_0\) gives the required implication for each weight vector. The expansion
and additivity lemmas of `FacetProjectionProof` extend it to arbitrary
geometric vectors, and applying it to \(n^{-1}\) gives the reverse implication.
The displacement can differ from \(\ell\) by a central direction, which the
Weyl group fixes. For the height condition, the restriction of a rational
group character pairs trivially with every chart coroot by
`LeviHeight.restrict_coroot`, so every generating reflection fixes it.

Finally `FacetIwahoriRestriction` identifies the possible actions on
restricted characters in both directions. Over the infinite ground field,
the scheme normalizer and centralizer on rational points agree with those
of the rational torus subgroup. Replacing a representative by a fixer
using `Chart.exists_fixing_factor` only changes it by a centralizer element,
which acts trivially on the characters.
