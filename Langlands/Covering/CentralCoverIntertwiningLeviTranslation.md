# Levi translation of covering intertwining integrals

Let \(F\) be a number field and \(G\) an affine, locally finite type
group scheme. The data include affine \(P,V,M'\), with \(M'\) locally
of finite type, geometric unipotent radicals \(U\) of \(P\) and \(V\)
of \(Q\), and closed immersions \(P\to G\) and \(V\to G\) via \(Q\).
A rational \(w\) gives the Weyl conjugation of the specified Levi maps,
with \(c:M'\to M\) in the source direction. A finite central topological
covering has a rational splitting \(\sigma\) and continuous homomorphic
lifts \(j_U,j_V\) of the adelic radicals that agree with \(\sigma\)
on rational points. A source Iwasawa compact \(K\) satisfies
\(P(\mathbb A_F)K=G(\mathbb A_F)\).

For a point \(m\in M'(\mathbb A_F)\), let \(b\) be a lift of its
image in \(G(\mathbb A_F)\). Write \(x=l(c(m))\in P(\mathbb A_F)\)
and \(\widetilde x=\sigma(w)^{-1}b\sigma(w)\). The projection of
\(\widetilde x\) is the image of \(x\).
For a continuous function \(\phi\) fixed by the lifted source radical,
`coverIntertwiningLeviTranslation` proves the identity for every
natural \(k\), covering point \(e\) and complex source parameter \(\lambda\).
\[
I_\lambda(\phi)(b^k e)
  = \bigl(\kappa\, x^\lambda\bigr)^k
    I_\lambda\bigl(y\mapsto \phi(\widetilde x^{\,k} y)\bigr)(e).
\]
Here \(I_\lambda\) is the covering intertwining integral. Conjugation
by the image of \(m\) gives \(\kappa\) as its Haar character on the target
radical divided by that on the closed stabilizer. The same nonzero
\(\kappa\) works for all \(K,\phi,\lambda,k,e\).
The original and translated integrands are integrable together.

The stabilizer-preserving conjugation family on the target radical
gives multiplicativity of the Haar ratio, so the ratio for \(m^k\)
is \(\kappa^k\). The closed-quotient change of variables moves \(b^k\)
through the radical lift. Conjugation by \(\sigma(w)\) transports
that power to the input translate \(\widetilde x^{\,k}\). Its
projection lies in \(P(\mathbb A_F)\), where the height power transforms
by \(x^{k\lambda}\). This factor is nonzero and comes out of the
integral, preserving integrability.
