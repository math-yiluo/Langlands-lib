# Interpolating elliptic determinant sums

Fix a number field \(K\), presentations \(p\) of its quadratic extensions,
a `TraceIndex` \(T\), an adelic volume on \(\mathrm{SL}_2\), and its
`OrbitalData` \(M\). The class measures in every assertion are the ones
specified by \(M\).

## Matching on rational points

`FiniteTests` requires a continuous compactly supported function on each
adelic norm-one torus. Only finitely many of these functions can be nonzero.
`exists_finiteTests` realizes any finitely supported complex table on the
disjoint union `TorusPoints p` of regular rational points. Restricting the
table to one torus preserves finiteness by injectivity of the inclusion.
Apply `AdelicTorus.exists_tests_iff`, then set the function to zero on every
torus outside the projection of the support.

For a compactly supported complex function \(f\) on adelic \(\mathrm{SL}_2\),
`total_support_finite` applies both to the stable total and to the signed
determinant total. The proof follows the support argument of
`SL2.torusValue_support_finite` before choosing any matching torus tests.
Project the finite support given by `OrbitalData.value_support_finite`
to traces, using `strongIndex` and `regularOrbitFiniteness`. Each fibre of
`T.tr` has cardinality two by `T.card`. Outside the inverse image of this
finite trace set, every summand vanishes.

`exists_matching` interpolates the signed total and uses `matchesTori_iff`
to obtain \(M.\mathrm{MatchesTori}\ f\ h\). `exists_matching_except`
allows one prescribed value in place of the signed total. The support
grows by at most one point, so even the other point at the same trace
still has its required value. The construction uses only regular rational
evaluations. It gives no smoothness assertion, local transfer identity or
compatibility with a previously specified test family.

## Individual determinant classes

For `Selection` \(P\) of a finite set of two-class coordinates indexed by
\(A\), `Selection.unit` is the characteristic function of the identity
in the complementary group `P.away`. Its signed sum `P.outside P.unit`
equals one because the sign is a character. At a regular rational point
\(z\) on the torus for \(E\), `exists_entries` realizes an arbitrary table
\(y:(A\to\mathrm{Bool})\to\mathbb C\) by a continuous compactly supported
adelic group test \(g\) with

\[
  \operatorname{entry}(M,g,E,z,P,x,b)=\mathbf{1}_{x=1}\,y(b).
\]

All orbital integrals at other elliptic traces vanish. Indeed, transport
the table back to the trace fibre by `fibre` and `P.assemble`. Its support
lies in the image of the finite set of bit vectors paired with the identity,
so `AdelicOrbit.exists_trace` applies. The entries at the inverse rational
point share this same trace fibre.
