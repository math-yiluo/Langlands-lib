# Generalized Weyl polynomials across the components of a K-group

The admissibility condition of Arthur, *A stable trace formula I. General
expansions*, §1, pp. 15–16, uses the generalized Weyl discriminant.
When localizing the expansions by semisimple part as in §7, Lemma 7.2,
the relevant classes can have representatives in different components.
`WeylConstancyStatement` records the following derived comparison.

First let \(M\) be a multiple group over a characteristic-zero field \(k\).
If \(x\) and \(y\) in components \(i\) and \(j\) are geometrically
conjugate in the sense of the frames of \(M\), the polynomials
\(\det((1+X)I-\operatorname{Ad}(x))\) and
\(\det((1+X)I-\operatorname{Ad}(y))\), computed in the respective
Lie algebras, are equal in \(k[X]\).

Next let \(G\) be a global K-group over a number field, with central
torus \(Z\), character \(\zeta\) and finite set \(S\) of places.
`GlobalCentralTorus.Character.WeylConstant` asserts that for a stable
semisimple part \(p\), every point of every semisimple class in \(p\)
has the same tuple of local polynomials as any point of the locus
over \(p\). The latter may have a nontrivial unipotent factor.
This equality concerns the full polynomials in the completions.
Whether a tuple is the localization of a single polynomial over the
number field is a separate arithmetic condition.
