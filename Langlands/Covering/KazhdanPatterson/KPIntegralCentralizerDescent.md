# Descent of the integral unit identity to the finite-order centralizer

Let \(g=su\) be the topological Jordan decomposition of an integral matrix.
Write \(T=Z(g)\) and \(M=Z(s^n)\). `KPIntegralCentralizerIdentity` is the
comparison of the normalized ordinary and covered orbital functions restricted
to the relative quotient \(T\backslash M\), with the original Weyl factors.
The comparison is quantified over regular right-invariant measures there.

The descent assumes a two-sided Haar measure on \(M\). When \(g^n\) is regular
semisimple, its centralizer is abelian and contains \(T\), so the Haar measure
on \(T\) is two-sided. The proof transports it to the subgroup of \(M\) and
chooses compatible measures for the three nested quotients. The two ambient
orbital functions are right-invariant under the integral subgroup and supported
over its image in \(M\backslash G\). Integration in stages introduces the mass
of this image as the same factor on both sides. Uniqueness up to scale of a
regular right-invariant quotient measure transfers the equality to every measure
in `KPHeckeIntegralIdentity`.

This is the support and measure reduction for the unit test in Kazhdan and
Patterson, *Towards a generalized Shimura correspondence* (1986), §5, using the
finite-order centralizer reduction of Kazhdan, *On lifting* (1984), pp. 226–227.
