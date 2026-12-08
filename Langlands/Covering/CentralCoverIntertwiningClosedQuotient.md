# Closed-quotient change of variables for covering intertwining integrals

Let \(F\) be a number field and \(G\) an affine, locally finite type
group scheme over \(F\). The data give closed immersions of a locally
finite type unipotent group \(U\) and an affine, smooth, connected
unipotent group \(V\) into \(G\), and a rational point \(w\). Write
\(N=V(\mathbb A_F)\) for the represented target, \(S=N\cap wU(\mathbb A_F)w^{-1}\)
for the closed stabilizer and \(\Gamma=V(F)\cap S\) for the rational
stabilizer. The measure on \(\Gamma\backslash N\) comes from Haar
measure on \(N\) normalized by \(\operatorname{vol}(V(F)\backslash N)=1\).

A finite central topological covering has a rational splitting \(\sigma\),
a homomorphism \(j_U\) lifting the source adelic subgroup and a
continuous homomorphism \(j_V\) lifting \(N\) and agreeing with \(\sigma\)
on \(V(F)\). The function \(\Phi\) on the covering is continuous and
left invariant under \(j_U\). The projection of a covering element
\(a\) induces by conjugation a topological group automorphism \(\alpha\)
of \(N\) preserving \(S\).

`coverIntertwiningIntegralConjugation` compares the integral of
\(\Phi(\sigma(w)^{-1}j_V(n)a e)\) on \(\Gamma\backslash N\) with the
integral of \(\Phi(\sigma(w)^{-1}a j_V(n)e)\) there. The first is the
second multiplied by the Haar character of \(\alpha\) on \(N\)
divided by its Haar character on \(S\), using `mulEquivHaarChar`
in both cases. The two integrands are integrable together.

The lift of a point of \(S\), conjugated by \(\sigma(w)^{-1}\),
agrees with the lift through \(j_U\). This allows the integrands to
descend to continuous functions on \(S\backslash N\), with one obtained
from the other by the inverse quotient automorphism. The proof uses
`intertwiningClosedQuotient` to push forward the rational quotient
measure and to compute the Haar factor on the closed quotient.
Multiplication of that measure by a finite nonzero factor preserves
integrability, giving the second assertion.
