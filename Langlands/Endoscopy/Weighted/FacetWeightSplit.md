# Splitting an Arthur hull weight inside a rational parabolic

`Facet.FaceSplittingStatement` states a paired form of Waldspurger,
*Endoscopie et changement de caractéristique, intégrales orbitales
pondérées*, §4.7, (4)–(5). It concerns the weights themselves, before
integration. The two inherited realizations have the same transport,
metric, base position, absolute roots \(S\) of \(M\), and root sets \(T,q\)
of the Levi \(L\) and parabolic \(Q\). The hypotheses include the good
characteristic and rank bounds, invariance of the metric, and the position
condition on the base point.

The ambient Euclidean space for the relative roots is the fixed apartment
`t.flat e ∅`. `rootVector` is the Riesz vector of the restriction of an
absolute root to that apartment. `rootVectors` removes zeros and repetitions.
The identity `inner_rootVector` gives the defining pairing. Applying it to
every nonzero restriction, and treating zero restrictions separately, proves
`centralSpace_rootVectors`. Thus the central flat `t.inside e S` in the fixed
apartment is the common kernel of the roots of \(M\).

`Inherited.Parabolic.faceWeight` takes the Euclidean volume of the hull of
the projected negative valuation heights for the chambers in \(Q\). As in
the quotient weight, all vertices are translated by the same vector.
`weight_mk` identifies the quotient weight at a representative with this
function. Left multiplication by \(M\) translates the original vertices by
a common vector, which cancels in their differences. Right multiplication
by the special compact preserves every height. These give `faceWeight_mul`
and `faceWeight_integral`.

The statement requires a common finite list of strict subparabolics
\(M\subseteq Q'\subsetneq Q\), realized in each field by parabolic data.
`InnerFace` records their absolute Levi and parabolic roots \(T',q'\).
`Enumerates` requires a relative root system for \(L\), a Levi space for
\(M\), and exactly one occurrence of each nonempty positive-root face.
For \(Q'\) the positive roots come from \((T\cap q')\setminus T'\), the
radical roots of \(Q'\cap L\). `InnerFace.kernel` uses `splittingFunction`
of `HeightSplitting` for this face in the relative root system of \(L\),
with the argument included from the central flat of \(L'\) into that of
\(M\).

In each field the required identity for all \(g,x\) is

\[
 v_M^Q(gx)=v_M^Q(g)+\sum_{Q'\subsetneq Q}
 v_M^{Q'}(g)\,u^Q_{Q'}\bigl(H_{Q'}(gx)-H_{Q'}(g)\bigr).
\]

The separate first term corresponds to the empty positive-root face,
whose splitting function is one. The functions and indices are common
to the two fields, while the group elements and valuation heights are
taken in each realization separately. This file states the splitting
identity and proves the elementary identifications and invariances above.
