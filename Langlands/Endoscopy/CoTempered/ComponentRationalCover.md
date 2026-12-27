# Fixed Weyl cover for a rational opposite source

Let \(R\) match the connected terminal family, and let \(m\) be the
lift of the inverse longest relative representative in
`ComponentRationalBruhat`. `Opposite` places the induction chart at the
transport of \(mP_Jm^{-1}\). `KillsRadical` requires its projection to
kill the transported \(mU_Jm^{-1}\). This is an inclusion in the
projection kernel.

For \(n\) the chosen lift of \(w^{-1}\), the representative before
transport is \(x=nm^{-1}\). The equality
\[
   x^{-1}zx=m(n^{-1}zn)m^{-1}
\]
turns the parabolic, radical and stabilizer tests from `Rational.Target`
into those of `FixedWeyl.RefinedFace`. `refined` also changes retained
roots into removed roots. For a minimal representative, `minimal_refined`
applies this to the target refinement computed from \(w\) and the source
index alone.

`exists_cover` assumes stability of the split torus and \(J\), a section
of the Weyl quotient, the two source conditions, and the matching family.
It also uses closed parabolics with compact left quotients, continuous
projections, radicals that are limits of compact subgroups, second
countability and a positive smooth inducing character. It constructs the
Weyl action from the stable torus and applies `Bruhat.exists_cover` to
the transported refinements. Thus the ordered orbits and the data for
the repeated fixed cells follow from these assumptions. The longest
representative is the identity in this cover.

This is the rational geometric step of the internal trace comparison for
AGIKMS Proposition B.3.2(2a), relating Theorem B.2.3(5) and §§B.4–B.5.
