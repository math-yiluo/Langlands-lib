# Kummer lines under homothety

Let \(k\) be a finite field, \(\ell\) a prime, \(n>0\) an integer with
a chosen primitive \(n\)-th root of unity in \(k\), and \(\chi\) a
character of \(\mathbf Z/n\) with values in the algebraic closure of
\(\mathbf Q_\ell\). The character may be trivial.

On the product over \(k\) of two punctured lines, with coordinates
\(x\) and \(t\), the first coordinate satisfies \(x=(xt)/t\). Pullback
of each Kummer line along a map from a connected scheme over \(k\)
gives the character line of the corresponding pulled-back section. Its
root of unity is the constant root from the base field. The quotient
comparison gives \(K_\chi(xt)\otimes K_{\chi^{-1}}(t)\cong K_\chi(x)\).

The degree-zero line \(K_\chi(xt)\) is locally free, so this comparison
also computes the derived tensor. The result is
`nonempty_iso_kummerLine_homothety`: in the derived category of
arithmetic coefficient modules on the product, the derived pullback of
\(K_\chi\) along the first projection is isomorphic to the derived
tensor product of the pullback of \(K_\chi\) along the multiplication
map and the pullback of \(K_{\chi^{-1}}\) along the second projection.

Assume in addition that \(\ell\) differs from the characteristic of
\(k\). Then the Kummer line in degree zero is a bounded constructible
complex, `boundedConstructibleKummerLine`, and
`nonempty_iso_boundedConstructibleKummerLine_homothety` is the same
comparison for the bounded constructible pullbacks and tensor product.
It uses the full inclusion into the derived category of arithmetic
coefficient modules.

This gives the coefficient comparison for the change of variables in
Laumon 1987, Proposition (1.4.3.2)(iii), p. 150. That proposition
assumes a nontrivial Kummer character; the tensor identity here holds
for every character.
