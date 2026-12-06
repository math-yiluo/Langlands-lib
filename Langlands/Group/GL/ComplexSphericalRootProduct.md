# The Gindikin–Karpelevich product for complex spherical functions

Let \(F\) be a nonarchimedean local field, \(\mathcal O\) its valuation
ring, \(q\) its residue cardinality and \(\pi\) a uniformizer of order one.
The function `spherical` on \(\mathrm{GL}_{m+1}(F)\) evaluates the full
complex exponent-lattice character \(\chi\) on the Iwasawa exponent
with respect to \(\pi\). Its value at the identity is one. For a Weyl
permutation \(w\), equip the inversion coordinates of the intertwining
domain with the product of the supplied additive Haar measure \(\mu\)
on \(F\). Under the bounds \(|z_{ij}|<1\) for the indicated roots, the
intertwining integral is the Weyl-translated spherical function
multiplied by
\[
\prod_{\substack{i<j\\w(j)<w(i)}}
  \mu(\mathcal O)\frac{1-q^{-1}z_{ij}}{1-z_{ij}},
\qquad z_{ij}=\chi(e_i-e_j)q^{j-i}.
\]
The character \(\chi\) includes the half modulus.
`sphericalIntertwiningScalar` is the displayed product.

`intertwining_spherical_product` proves the formula by induction on the
inversion count. At a descent \(s=(k,k+1)\), Fubini gives the composition
of the integrals of \(ws\) and \(s\). The rank-one evaluation supplies
the factor at \((k,k+1)\). The remaining roots are those of \(ws\),
transported by \(s\), and their values for the translated character
agree with the original values at those transported roots.
The multiplicative law for the inversion-root modulus follows by
applying the positive Weyl action law to the trivial character.

The proof uses the linear form of the length induction in
D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*,
Publ. Math. IHÉS 59 (1984), §I.2, pp. 62–65, Propositions I.2.3–I.2.4.
