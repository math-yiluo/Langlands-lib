# Integral points of the full Kostant stabilizer

`Langlands.Ngo.KostantIntegralStabilizerStatement` concerns the kernel
calculation for the action in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §§3.3 and 8.5.8. Fix a `KostantOrbit` with generic parameter
\(c\) and an integral parameter \(a\) extending \(c\). The hypothesis
`IsSectionModel` identifies \(M\) with the pullback along \(a\) of the
full centralizer of the section, including the generic identification with
the cameral torus \(J\).

For every valued extension \(L/F\), let \(\iota\) be the map from
\(J(L)\) to the ambient \(G(L)\) given by the marked Lie stabilizer.
Writing \(\mathcal G\) for the ambient model, the conclusion
`ReductiveLieOrbit.IntegralStabilizer` is
\[
    \iota(j)\in\mathcal G(\mathcal O_L)
    \quad\Longleftrightarrow\quad j\in M(\mathcal O_L).
\]

This is the closed subgroup argument for the first test of
`IntegralOrbitTorsorStatement`. The compatibility `KostantOrbit.inclusion`
relates the two generic inclusions, and the integral section stabilizer
is closed in the ambient group. This assertion concerns the full model
and imposes no discriminant bound. Integral conjugacy is a separate test.
