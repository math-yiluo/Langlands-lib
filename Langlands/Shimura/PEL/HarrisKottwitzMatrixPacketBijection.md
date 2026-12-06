# The signature-matrix packet and the distinguished packet are in bijection

Kottwitz, *On the \(\lambda\)-adic representations associated to some simple
Shimura varieties*, §1, p. 655, identifies the real points of the
multiplier-one group with a product of unitary groups, and on p. 657 specifies
the discrete-series packet by the central and infinitesimal characters of the
contragredient coefficient. With the signatures of Harris and Taylor, *The
Geometry and Cohomology of Some Simple Shimura Varieties*, §I.7, Lemma I.7.1(2),
pp. 52–53 (with the sign of the Hermitian form reversed), one factor has
signature \((n-1,1)\) and the others are positive definite. This module
compares, on the matrix model, the packet of the signature unitary group with
the packet of the distinguished factor. One direction is the injection by
multiplicity spaces of `HarrisKottwitzMatrixDistinguishedEmbedding`; the other
is the tensor-product realization \(R\mapsto\tau\otimes R\) for a fixed
eligible representation \(\tau\) of the compact complement, constructed in
`HarrisKottwitzMatrixProductRealization`.

Notation: \(U\) is `HarrisUnitaryGroup n I d`, \(U_1\) the distinguished factor
`HarrisUnitaryGroup n Unit ()`, \(J\) the compact complement
`harrisMatrixCompactComplement n d`. \(\omega,\mu,\nu\) are measures on
\(U,U_1,J\), \(\eta\) a character of the centre of \(U\) and \(\xi\) a Lie action
of `HarrisUnitaryLieAlgebra n I` on a complex vector space \(V_0\).
\(Q\) is `HarrisMatrixPacketClasses n I d ω η ξ`, the bounded-equivalence classes
of signature-matrix packet members, and \(Q_1\) is
`HarrisMatrixPacketClasses n Unit () μ η₁ ξ₁` with
\(\eta_1=\eta\circ\)`harrisMatrixDistinguishedCenterInclusion n d` and
\(\xi_1=\xi\circ\)`harrisFactorLieInclusion n d`.

## Eligible types

`IsHarrisMatrixEligibleType n d η ξ τ dτ`, for a monoid homomorphism
\(\tau\colon J\to M_m(\mathbb C)\) and a Lie algebra homomorphism
\(d\tau\colon\)`HarrisUnitaryLieAlgebra n I`\(\to M_m(\mathbb C)\), is the
conjunction of:

1. \(m>0\);
2. \(\tau\) is continuous;
3. every \(\tau(c)\) is a unitary matrix;
4. the only \(\tau\)-stable subspaces of \(\mathbb C^m\) are \(0\) and
   \(\mathbb C^m\);
5. for every curve \(\gamma\) in \(U\) tangent to \(X\) (`IsHarrisUnitaryTangent`),
   each entry of \(t\mapsto\tau(e^{-1}(\gamma(t))_2)\) has derivative the
   corresponding entry of \(d\tau(X)\) at \(0\), where \(e\) is
   `harrisMatrixUnitaryProductEquiv n d`;
6. \(\tau(c_k)\,d\tau(X)=d\tau(\mathrm{Ad}(k)X)\,\tau(c_k)\) for \(k\) in the
   compact testing subgroup `harrisUnitaryCompact n I d`, with \(c_k\) the
   \(J\)-component of \(e^{-1}(k)\);
7. \(\tau(c)=\eta(c)\cdot 1\) for every \(c\in J\) central in \(U\);
8. \(d\tau\) vanishes on the image of `harrisFactorLieInclusion n d`;
9. for every place \(i\ne d\), \(\xi\) restricted to the place \(i\)
   (`harrisMatrixPlaceLie n I i`) and \(d\tau\) restricted to the place \(i\),
   acting on \(\mathbb C^m\) through `Matrix.toLinAlgEquiv'`, have a common
   infinitesimal character (`HasCommonInfinitesimalCharacter`).

Conditions 1–6 are the hypotheses of the product realization
`harrisMatrixProductRepresentation` (`HarrisKottwitzMatrixProductRealization`)
together with unitarity; 7 gives its central character and 8–9 its infinitesimal
character (`HarrisKottwitzMatrixProductInfinitesimal`).

## The embedding of the distinguished packet

`HarrisMatrixProductPacketEmbeddingStatement n d ω μ ν η ξ` (with `[Finite I]`)
says: for Haar measures \(\omega,\mu,\nu\) and an eligible \((\tau,d\tau)\), there
is an injection \(Q_1\hookrightarrow Q\).

`harrisMatrixProductPacketEmbedding_statement` proves it with the map
\([R]\mapsto[\tau\otimes R]\), where \(\tau\otimes R\) is
`harrisMatrixProductRepresentation n d R τ dτ …`:

- *Membership.* For a member \(R\) of the distinguished packet,
  `harrisMatrixProductRealization_statement` gives square-integrability of
  \(\tau\otimes R\) for \(\omega\) and central character \(\eta\), and
  `harrisMatrixProductInfinitesimal_statement` gives the infinitesimal character
  of \(\xi\) (from that of \(\xi_1\) for \(R\) and conditions 8–9).
- *Well defined.* `harrisMatrixProductAction_equivalent`: \(R\cong R'\) gives
  \(\tau\otimes R\cong\tau\otimes R'\).
- *Injective.* If \(\tau\otimes R\cong\tau\otimes R'\), then by
  `harrisMatrixMultiplicityEquivalence_statement` their distinguished
  \(\tau\)-multiplicity realizations are equivalent, and by
  `harrisMatrixProductMultiplicity_isEquivalent` these are equivalent to \(R\)
  and \(R'\); so \(R\cong R'\).

## The bijection

`HarrisMatrixPacketDistinguishedBijectionStatement n d ω μ ν η ξ` (with
`[Finite I]` and `[Nontrivial V₀]`) says: for Haar measures \(\omega,\mu,\nu\) and
an eligible \((\tau,d\tau)\), there is a bijection \(Q\simeq Q_1\).

`harrisMatrixPacketDistinguishedBijection_statement` combines the injection
\(Q\hookrightarrow Q_1\) of `harrisMatrixPacketDistinguishedEmbedding_statement`
(`HarrisKottwitzMatrixDistinguishedEmbedding`) with the injection
\(Q_1\hookrightarrow Q\) above by the Schröder–Bernstein theorem
(`Function.Embedding.antisymm`).

The module takes the eligible type as a hypothesis; it does not construct one.
