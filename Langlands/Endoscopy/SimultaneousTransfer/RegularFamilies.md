# Simultaneous transfer by auxiliary test functions

For the forward matching and common constant term in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I, I.4.11(i), pp. 95–96, this construction gives a linear choice of actual auxiliary functions on the domain of separate elliptic solutions. The setting is that of `RegularSimultaneous`, with `RowLaws` and a compatible `LocalFamily` over a characteristic-zero nonarchimedean local field.

## A linear choice preserving support

For a test space with orbital quotient $q$ and a subspace $U$ of tests, `Tests.section_submodule` produces a linear section of $q$ mapping $q(U)$ back into $U$. Split the surjection from $U$ to $q(U)$ and extend the splitting linearly to the whole quotient with values in $U$. Write $a$ for this extension followed by inclusion. If $b$ is an arbitrary section, then
\[
 x\longmapsto a(x)+b(x-q(a(x)))
\]
is a section and its second term vanishes on $q(U)$.

`LocalMatching.strongTests` consists of auxiliary functions supported over the strong norm locus. The subspace `supportSpace` imposes this condition at elliptic coordinates. It imposes no restriction at the other coordinates. Injectivity of the elliptic indexing map gives `supportSpace_top`.

`LocalFamily.domainTests` applies the sections to the coordinates of `domainTransfer`. Its class is exactly the given simultaneous solution. Thus its functions satisfy the stable symmetry, restriction and vanishing conditions of `compatibleTests` and the measured elliptic equations of `matchesTests`. At each elliptic coordinate, determination of the solution class ensures that a representative supported over the strong locus is chosen whenever one exists. In `regular_auxiliary`, separate transfer for regular support supplies such representatives at every elliptic coordinate under `SliceVariation` at these coordinates.

## Shared parabolic test

`matchesProper_of_top` takes any compatible functions satisfying the elliptic equations, with `SliceVariation` at the proper coordinates. Their simultaneous class satisfies the proper equations by `simultaneous_lower`. For each source Levi, `SourceLevi.onTests` realizes the source constant term by the normalized parabolic integral. The same function therefore gives the required matching sums at every occurrence over that Levi. The conclusion `matchesProper` retains both the pointwise formula for this function and every lower row equality. This comparison uses no global existence hypothesis on the proper systems.
