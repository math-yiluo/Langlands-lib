# Invariant clopen neighbourhoods of semisimple elements

Let \(s\) be a semisimple element of a finite-dimensional semisimple algebra \(A\)
over a complete, locally compact, ultrametric perfect field \(F\). Write \(C\)
for the centralizer algebra of \(s\). The theorem
`exists_clopen_neighborhood_conjugate_into_slice` gives an invariant clopen
neighbourhood of \(s\) whose elements admit conjugate representatives in
\(s+\{z\in C:\lVert z\rVert<\varepsilon\}\) for any \(\varepsilon>0\).
Semisimplicity is measured using left multiplication on \(A\).

The polynomial selector gives a continuous, conjugation-equivariant root
\(r(x)\) of a fixed separable polynomial near the characteristic coefficients
of \(s\). The difference \(s-r(s)\) is both nilpotent and semisimple, so
\(r(s)=s\). The conjugacy class of \(s\) is clopen within the separable root
locus. Restricting to its inverse image under \(r\) lets us conjugate every
\(x\) under consideration to a point where \(r(x)=s\). The difference
\(x-s\) at such a point belongs to \(C\).

Choose a compact set of orbit representatives for integral elements of \(C\)
using `ConjugationDomain.exists_isCompact_conj_of_integral`. A nonzero scalar
\(t\) of sufficiently small norm takes that compact set into the desired ball
in \(C\). Impose the clopen condition that the characteristic polynomial of
left multiplication by \(t^{-1}(x-r(x))\) has integral coefficients. Its
Cayley–Hamilton identity holds in \(A\), hence in \(C\) after conjugation.
A unit of \(C\) therefore takes the scaled difference into the compact set.
This conjugation fixes \(s\). Undoing the scaling gives the required
representative in the slice.
