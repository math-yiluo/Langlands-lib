# Naturality of derived sections in the section functor

Let \(C\) and \(D\) be abelian categories with derived categories, with
enough injectives in \(C\), and let \(\tau : F \to G\) be a natural
transformation of additive functors \(C \to D\). The module
`Langlands.Cohomology.RightDerivedSequence` provides, for such a functor,
the bounded-below derived complex `derivedComplex F` of a coefficient
object, its comparisons `homologyIso F I n` (for an injective resolution
\(I\)) and `homologyNatIso F n` with the ordinary right derived functor
\(R^nF\), and the connecting morphisms `derivedδ` and `rightDerivedδ` of a
short exact sequence. This module proves that all of these are natural in
\(F\).

- `derivedComplexMap τ : derivedComplex F ⟶ derivedComplex G` is the
  transformation of bounded-below derived functors induced by \(\tau\),
  restricted to objects placed in degree zero.
- `homologyIso_hom_commutes τ I n`: the \(n\)-th homology of
  `derivedComplexMap τ` at \(X\), followed by `homologyIso G I n`, equals
  `homologyIso F I n` followed by \(R^n\tau_X\), for every injective
  resolution \(I\) of \(X\).
- `homologyNatIso_hom_commutes τ n` is the same statement for the natural
  isomorphisms `homologyNatIso`.
- `derivedδ_commutes τ hS n₀ n₁ h`: for a short exact sequence
  \(0 \to S_1 \to S_2 \to S_3 \to 0\) and integers with \(n_0+1=n_1\), the
  derived connecting morphisms of \(F\) and \(G\) commute with the
  homology maps of `derivedComplexMap τ` at \(S_3\) and \(S_1\).
- `rightDerivedδ_commutes τ hS n₀ n₁ h`: for natural numbers with
  \(n_0+1=n_1\),
  \(R^{n_1}\tau_{S_1} \circ \delta_F = \delta_G \circ R^{n_0}\tau_{S_3}\)
  as maps \(R^{n_0}F(S_3) \to R^{n_1}G(S_1)\).

The proof of `homologyIso_hom_commutes` compares, on a chosen injective
resolution, the derived transformation with \(\tau\) applied termwise to
the resolution, using that the right-derived unit is an isomorphism at a
complex of injectives, and then transports through the comparison with
extension by zero from \(\mathbf N\) to \(\mathbf Z\). For the connecting
morphisms, `derivedComplexMap τ` commutes with shifts and so gives a
morphism of the two derived triangles of \(S\). Naturality of the homology
sequence connecting morphism for that morphism of triangles gives
`derivedδ_commutes`, and `homologyNatIso_hom_commutes` transports it to
`rightDerivedδ_commutes`.

This is standard homological algebra (naturality of the long exact
sequence of right derived functors), used here for the edge sequence in
`Langlands.Cohomology.TwoDegreeResolution`.
