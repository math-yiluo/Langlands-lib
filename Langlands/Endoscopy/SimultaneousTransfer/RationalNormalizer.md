# The normalizer of a rational twisted Levi chart

In *Stabilisation de la formule des traces tordue*, vol. I, I.3.1, p. 57,
Mœglin and Waldspurger pass from the normalizer of a twisted Levi to its
quotient by the Levi group. Here `SourceLevi.rationalNormalizer` is the
setwise stabilizer in \(G(F)\) of the rational twisted chart
\(j(M(F))\), where \(j(x)=i(x)z\). The construction works on rational
points and does not compare this stabilizer to a scheme normalizer.

`preserves` expresses inclusion of the inverse conjugate in the original
chart. Requiring this for both \(g\) and \(g^{-1}\) gives a subgroup,
since inverse conjugation by \(gh\) is inverse conjugation by \(g\)
followed by inverse conjugation by \(h\). The chart intertwines conjugation
in the two spaces, so the subgroup contains \(i(M(F))\).

For each element of the subgroup, injectivity of \(j\) gives a unique map
\(t_g\) of the twisted coordinates with
\(j(t_g(y))=g^{-1}j(y)g\) in the twisted space. It is continuous by the
embedding of the Levi times the unipotent radical, restricted to radical
coordinate \(1\). The map for \(g^{-1}\) provides the continuous inverse
in `twistedMap`.

The map \(x\mapsto t_g(x)t_g(1)^{-1}\) has image
\(g^{-1}i(x)g\) under \(i\), since the factors coming from the origin and
the twist cancel. This gives the continuous group automorphism `groupMap`
and proves normality of `inside`, the image of the Levi in the stabilizer.
`Weyl` is the resulting quotient group. No finiteness assertion or
invariance of measures is needed for these constructions.
