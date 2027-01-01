# Constructing enough punctured opens

`enoughPunctures` proves the geometric hypothesis in `PuncturedTests` for
any additive character. Fix a relative affine line $p:Y\to X$ with coordinate
$q$, a perverse object $A$ and a finite point $y$ on $Y$.

Take the image of `criticalSupport` of $A$ as the finite set of base points
in `exists_goodPuncture`. This supplies a finite point $d$ of the coordinate
line, distinct from $q(y)$, with residue field $E$ of order greater than two.
At each of the specified base points, the restriction to the line over a
smooth locally closed test scheme has lisse cohomology near the inverse image
of $d$. Boundedness and local freeness of the cohomology imply dualizability
there. This is the passage to `CleanAt` in `existsCleanPoint`.

`translatedPuncture` puts a chosen lift of $d$ at zero over $E$.
`translatedFamily` changes the base by the finite étale surjection
$\operatorname{Spec} E\to\operatorname{Spec} k$. The defining pullback
square for the translated coordinate cancels from the square for the original
coordinate, leaving a relative line in the new coordinate. `puncturedOpen`
pulls back the basic open of nonzero coordinates. Every point omitted by this
open maps into $q^{-1}(d)$, so a lift of $y$ belongs to the open.

Integral pullback preserves the upper perverse bound and maps every critical
point into the original critical support. Thus `CleanAt.pullback` gives the
required local dualizability at the new critical images. Use the nontrivial
character of `existsKummerCharacter` for the twist on the open. Its Kummer
line becomes trivial on a finite étale cover. Finally `phaseUpper_of_clean`
gives the compact projection inequalities for the extension by zero of the
twisted restriction, including the further base changes in `PhaseUpper`.
