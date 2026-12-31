# The exceptional locus in the inner case

The first step of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.3.4, p. 790, excludes the particular triplets
of vol. 1, III.6.2, pp. 379–382, from the quasi-split inner case. The
exceptional locus of VII.3.3 is then empty.

`DescentOuterStatement` isolates the root-theoretic reason. Let \(E/F\)
be finite separable and let \(H/E\) be an affine group scheme locally of
finite type with a split pinning \(p\). If the automorphism of
\(\operatorname{Res}_{E/F}H\) induced by an automorphism \(\theta\) of
the pinning is conjugation by a point after base change to \(\bar F\),
then the permutation of all root indices induced by \(\theta\) is the
identity.

For a number field this implies that a triplet with geometrically inner
twist cannot satisfy `Triplet.Particular`. That definition allows an
inner correction at the marked point and an isomorphism to a restriction
of scalars, and requires diagram order two or three. Consequently every
system satisfies `System.Parameters.InnerExclusion`, and for every choice
of parameter coordinates each inner occurrence has empty global
exceptional locus. This assertion involves no measure normalization.
