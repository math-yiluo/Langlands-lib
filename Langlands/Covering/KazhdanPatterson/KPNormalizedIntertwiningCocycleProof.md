# The normalized intertwining cocycle on flat values

`Langlands.KazhdanPatterson.kpNormalizedIntertwiningCocycle` proves
`KPNormalizedIntertwiningCocycleStatement` for the number field cover built
from the Kazhdan–Patterson Hilbert symbol, with its rational splitting,
an injective coefficient character and a covolume-one additive Haar measure.
Let \(N\) be a normalized intertwining family. Write \(F\) for a flat family
through an inducing section of character \(\omega\) and exponent \(l\), and
\(b\nu=\nu\circ b^{-1}\). Suppose that
\[
 n\big((l_j+\Re\nu_j)-(l_i+\Re\nu_i)\big)<1\qquad(i<j)
\]
holds for both \((l,\nu)\) and \((l\circ b^{-1},b\nu)\).
Then \(N(b)(F(\nu))\) is the flat value at \(b\nu\) of a section of the
conjugate character. For every permutation \(a\),
\[
 N(ab)(F(\nu))=N(a)\big(N(b)(F(\nu))\big).
\]

## Proof

The proof uses `IsKPNormalizedIntertwiningFamily.flatValueCocycleAt_of_simple`.
Its arithmetic inputs are the existence of the root Hecke characters and
the annihilation of the commutator of two lifts along the same coroot by
\(n(n-1)/2\). Both follow from `KPRootPowerHeckeExistence` for the Weil
Hilbert symbol. The witness for the first conclusion is
`kpNormalizedFlatSection D N b F ν`, obtained by removing the height twist
at \(b\nu\). The section membership theorem gives the required character,
and restoring the twist recovers the operator value.

For the composition identity the reduction asks for two laws for each
adjacent transposition \(s=(i,j)\), with \(j=i+1\).

1. If \(u(i)<u(j)\), then \(N(us)=N(u)N(s)\) on the specified flat values.
   `exists_kpIntertwiningNormalizationFactors` chooses reciprocal root
   characters and completed functions. For every parameter in the source
   strip, `kpNormalizedFlatSection_mem_sections` places the untwisted inner
   value in the inducing space for the Weyl conjugate. These are the inputs
   to `flatValue_mul_adjacent_of_lt`. That result compares the two outer
   integrals on a nonempty open set of regular parameters, using length
   additivity, and extends the equality by holomorphy on the common strip.
2. Applying \(N(s)\) twice recovers the original flat value.
   `WeilHilbertSymbol.kpNormalizedFlatAdjacentSquare` proves this for positive
   rank by the square law on conjugate star averages and reduction to
   compact-finite sections. In rank zero there is no index \(i\).

For a descent of \(u\), the increasing law for \(us\) on the transformed
section and the square law give the composition identity for \(u,s\).
The reduction then inducts on the inversion count of \(b\). Write
\(b=b's\) at an adjacent descent. The inversion of \(s\) is an inversion
of \(b\), so the two given strip conditions imply the intermediate one
for \(s\nu\). The induction hypothesis applies to \(b'\) on the section
obtained after \(s\). The right-adjacent identity for \(ab'\) and for
\(b'\) gives the desired equality, with the identity permutation as the
base case.
