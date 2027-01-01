# Jacquet transfer from identities on deep translates

`PacketTable.GLComparison.principalJacquet` proves
[`JacquetStatement`](LocalPrincipalJacquet.md). It gives the central
translation argument for the principal comparison in Xu, *On Mœglin's
parametrization of Arthur packets for p-adic quasisplit Sp(N) and SO(N)*,
Appendix A, (A.2), assuming `PrincipalData.DeepLifts`. This hypothesis
supplies the matching lifts and the normalized trace identities on
sufficiently deep translates.

## A finite-dimensional trace sequence

`CentralTrace.Sequence` records a linear observation of iterates of an
injective endomorphism of a finite-dimensional complex vector space.
`CentralTrace.twisted` and `CentralTrace.ordinary` produce such sequences
from central translates. `CentralTrace.sums` and `CentralTrace.weighted`
handle finite sums and weights of the form \(c\chi^n\) with \(\chi\ne0\).
`CentralTrace.at_zero` recovers equality at zero from eventual equality.

For an admissible representation \(\rho\) let \(T=\rho(\phi)\) denote
the integrated operator of a test function. For a central element \(a\),
the map \(\rho(a)\) intertwines \(\rho\) with itself. It therefore
commutes with \(T\) and preserves its finite-dimensional image \(U\).
Let \(D\) be the restriction of \(\rho(a)\) to \(U\), which is injective.
For a twisting endomorphism \(A\), write \(F=TA\) with codomain \(U\),
and let \(j\) denote the inclusion of \(U\).

Left translation of \(\phi\) by \(a^n\) gives the twisted operator
\(jD^n F\). Cyclicity of the finite-rank trace through this factorization
gives the value \(\operatorname{tr}_U((Fj)D^n)\). Thus the trace sequence
is a linear observation of the iterates of left multiplication by \(D\)
on \(\operatorname{End}(U)\), starting from the identity. This operator
is injective. Taking \(A=1\) gives the ordinary character case.

## Returning to the original tests

`CentralTrace.Sequence` expresses the form \(n\mapsto \ell(D^n x)\)
for a finite-dimensional space and an injective operator. Multiplying
by \(c\chi^n\) amounts to replacing \(\ell\) by \(c\ell\) and \(D\) by
\(\chi D\) with \(\chi\ne0\). Products of spaces realize finite sums
and differences. For an eventually vanishing difference, apply
`EllipticDensity.mem_of_eventually_pow` to the kernel of its linear
functional. The initial vector lies in this kernel, so the difference
vanishes at zero.

Fix matching Levi tests and a virtual character \(v\) giving the input
trace on matching ambient pairs. The ordinary trace identities may have
different thresholds for each irreducible \(\pi\). Intersect them over
the finite support of \(v\) and impose the eventual matching and twisted
trace identities on the same lifts. Expanding `ECR.Spectrum.realize`
then gives, for all sufficiently large \(n\),

$$
 J_s(L_{a^n}\phi)
 = \sum_{\pi\in\operatorname{supp}(v)}
   \sum_{b\in\operatorname{weyl}(s)}
   v(\pi)\,\chi_b^n\,J_{q_b}(\pi)(L_{(a'_b)^n}\psi_b).
$$

Here \(L\) denotes left translation and \(q_b\) is the projected
parabolic label. The two sides are trace sequences of the form above.
Apply `CentralTrace.at_zero` and interchange the finite sums. Each
translation becomes the identity and each \(\chi_b^0\) equals one.
The coefficients \(v(\pi)\) remain, so the inner sum over \(\pi\)
is exactly `Ordinary.jacSum`. Summing over the Weyl labels gives
[`PrincipalData.Jacquet`](LocalPrincipalData.md).
