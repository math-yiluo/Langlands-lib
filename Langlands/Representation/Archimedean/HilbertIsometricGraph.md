# Isometries and sections of a closed Hilbert graph

For two complex-linear maps \(i:S\to H_1\) and \(L:S\to H_2\), the submodule
`HilbertIsometricGraph.closure i L` is the closure of the pairs \((i(s),L(s))\)
in the Hilbert direct sum. The map `inclusion` has dense range there. The
continuous linear maps `fst` and `snd` recover the two coordinates on these
pairs.

A linear equivalence on \(S\) that preserves both coordinate norms preserves
the direct-sum norm. The construction `isometry` extends it to a linear
isometry equivalence of the closure by `LinearEquiv.extendOfIsometry`.

The theorem `exists_equivariantSection` assumes a group acts irreducibly and
unitarily on \(H_2\), \(L\) has dense range, and for each group element there
is a linear equivalence of \(S\) preserving the first coordinate norm and
intertwining \(L\) with the action on \(H_2\). The theorem supplies the
isometry equivalences on the closure and an equivariant continuous linear
right inverse to \(Q=\mathrm{snd}\). The intertwining identity for \(Q\)
extends from the dense pairs by continuity. The adjoint \(Q^*\) intertwines
in the other direction, by testing against vectors in the range of the
isometry equivalence. Schur's lemma in `UnitaryCommutant` makes \(QQ^*\)
a scalar operator. If the scalar were zero, \(Q^*v\) would vanish for
every \(v\), and the dense second coordinates would force \(v=0\).
Multiplying \(Q^*\) by the inverse scalar gives the section.

The common domain \(S\) is a complex vector space, with the Hilbert topology
used on the space of pairs.
