# Takeda's inclusion of induced functions in the smooth automorphic forms

`metaplecticInducedFunctionsAutomorphic` proves the inclusion (3.13) in
S. Takeda, *Remarks on metaplectic tensor products for covers of \(\mathrm{GL}_r\)*,
Pacific J. Math. 290 (2017), 199–230, p. 214, for the scalar induced space
\(\Pi\) defined by `metaplecticInducedFunctions`. Continuity, finite level,
and archimedean smoothness are part of membership in that space.

The theorem assumes a number field \(K\), a block shape \(B\) of positive rank
\(r\), a positive power exponent \(n\), and a surjective homomorphism
\(p\colon E\to\mathrm{GL}_r(\mathbb{A}_K)\) of topological groups that is a
local homeomorphism. The homomorphism \(s\) lifts the rational points, and
the coefficient homomorphism \(\iota\colon A\to E\) has image in \(\ker p\).
The condition `HasPowerBlockCommutation` says that the preimage in each
covered block of the matrices whose determinant is an \(n\)th power in
the ideles commutes with every distinct covered block. Each complex subspace
\(V_i\) is contained in the smooth genuine automorphic forms on its covered
block for the restricted coefficient map, the common character
\(\varepsilon\colon A\to\mathbb{C}^{\times}\), and the restricted rational
lift. The conclusion uses the coefficient map on the Levi, \(\varepsilon\),
and \(s\).
[MetaplecticInducedFunctionsAutomorphicStatement](GlobalMetaplecticTensorProductStatements.md)

At each Levi point the translated restriction has a finite block expansion.
To prove genuineness, the coefficient element is placed in a single block. It
has projection one, so it belongs to that block's power subgroup. The
corresponding factor of every product in the expansion transforms by the
character while the other factors are evaluated at the identity. To prove
rational invariance, the lifted rational Levi element is the ordered product
of the lifts of its rational block coordinates. Every factor of the expansion
has the same value at its rational lift as at the identity.

The theorem `coveredBlockProduct_mul_surjective` gives the multiplicative
surjection of the ordered block product corresponding to Takeda's (3.10).
The hypothesis \(n>0\) is used in `exists_finiteRepresentatives_coveredLevi`
to obtain a finite set of right representatives with trivial archimedean
projection. The derivative expansion at these representatives transfers
centre finiteness and uniform moderate growth from the block forms.
Together these properties give membership in `smoothGenuineLeviAutomorphicForms`.
