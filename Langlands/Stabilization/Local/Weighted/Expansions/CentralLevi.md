# Extending the inducing representation across the ambient centre

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.2.4, printed p. 329, extend the inducing representation to
\(Z(H;F)M(F)\) by the rule
\[
\rho(zm)=\chi(z)\sigma(m).
\]
Here the ambient group in Lean is the larger Levi \(M_H(F)\).
Consequently the chosen central subgroup \(Z\), corresponding to
\(Z(H;F)\), may be smaller than the centre of that Levi. The formula
uses an ordinary unitary character and introduces no modulus factor.

`CentralLeviStatement` gives the extension for closed subgroups \(Z,M\)
of a Hausdorff locally compact, sigma-compact nonarchimedean group,
with \(Z\) central and \(ZM\) of finite index. The product subgroup
is open. For an admissible irreducible representation \(\sigma\) of
\(M\) with unitary central character there exist a smooth unitary
character \(\chi\) of \(Z\) and an admissible irreducible representation
\(\rho\) of \(ZM\) with the displayed action and a unitary central
character on its full centre. Taking either factor equal to the identity
gives the two restrictions, so in particular the characters agree on
the intersection.

`ImplementsOn` is the identity \(A\sigma(x)=\sigma(\alpha(x))A\)
whenever both arguments belong to the subgroup. For an automorphism
fixing \(Z\) pointwise and sending \(M\) into itself the same operators
implement it on \(M\) and on \(ZM\). This covers conjugation by the
normalizing element in the formula for \(A_H\), and by powers of
\(\delta\) when computing the period. It follows by factoring an
argument into its central and Levi parts. No discrete-series criterion
is asserted here.
