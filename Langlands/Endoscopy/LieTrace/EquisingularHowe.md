# Howe finiteness for equisingular weighted integrals

`EquisingularHoweStatement` treats the integral case of Waldspurger,
*Une formule des traces locale pour les algèbres de Lie p-adiques*
(1995), IV.1, p. 54. It uses the integral of III.1, p. 48, including
orbits with nonzero nilpotent part for which the indicated centralizer
conditions hold. The induction on proper Levi terms is motivated by IV.5,
p. 59, and the conjugation formula of III.3(f), p. 50.

Work over a nonarchimedean local field of characteristic zero. Use a
common Levi \(M\), a family of ambient groups \(G_j\), and Arthur heights
for \(M\) in each \(G_j\), with a common real inner product space and
subspace \(a\). Require the base parabolic coordinates to have origin
one, and assume existence of rational Jordan data for each point of
\(M(F)\) in each of the given height systems. These group hypotheses
allow comparison with group orbits of small exponential dilations.

Let \(X_i\) range in the \(M(F)\)-saturation of a compact set in
\(\mathfrak m(F)\). Write \(Y_{j,i}\) for the image `leviPoint` of
\(X_i\) under the differential of the base inclusion. Give each ambient
group a Haar measure and each orbit a measure on its full stabilizer and
the corresponding quotient measure. Require the full rational stabilizer
of \(Y_{j,i}\) to lie in the image of \(M(F)\).

For each proper face at \(j\) require a member \(G_k\) with precisely
the Levi roots of that face. The parabolic coordinates and projections
must satisfy `RefinesFace` after transporting heights by `atRoots`.
For every \(i\), `CompatibleEquisingularOrbit` identifies the two
representatives under inclusion and imposes the Lie centralizer inclusion,
the Iwasawa measure identity and matching of Haar measures under the
isomorphism of full rational stabilizers. Construction of these systems
is outside the statement.

The conclusion for each \(j\) gives absolute integrability of every
`equisingularDensity` and complex-linear forms
\[
 D_i(f)=J_M^{G_j}(Y_{j,i},f).
\]
They vanish on tests zero on the corresponding orbit. For any open
additive subgroup of \(\mathfrak g_j(F)\), the restrictions of these forms
to tests invariant by that subgroup span a finite-dimensional space.
This is the assertion `HoweFinite`. The finite-dimensional image in IV.1
is expressed using the images of the generators. The limit distributions
of III.2 require a further argument.
