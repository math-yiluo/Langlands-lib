# Proof of the existence of elliptic maximal tori over local fields

`localEllipticTorus` proves [`LocalEllipticTorusStatement`](EllipticTorus.md):
every quasi-split group $G$ over a nonarchimedean local field $F$, with any
separable closure $K$, has a `Choice F G` whose simply connected inverse image
torus $U$ has no nonzero Galois-fixed cocharacter in $X_*(U_K)$. Positive
characteristic and ramified groups are included, as in the statement.

The proof assembles reductions in the Library with proofs of their inputs:

- `localEllipticTorusReduction` proves
  [`LocalEllipticTorusReductionStatement`](EllipticTorusReduction.md): the
  target follows from `ScTorusRootDatumStatement`,
  `WeylTwistRealizationStatement` and `EllipticWeylTwistStatement`;
- `scTorusRootDatum` proves `ScTorusRootDatumStatement` (the Galois root datum
  of the inverse image torus);
- `EllipticWeylTwistProof.ellipticWeylTwist` proves
  `EllipticWeylTwistStatement` (existence of a Weyl twist without nonzero fixed
  coweights);
- `weylTwistRealizationReduction` proves
  [`WeylTwistRealizationReductionStatement`](WeylTwistRealizationReduction.md):
  `WeylTwistRealizationStatement` follows from `NormalizerCocycleLiftStatement`
  (lifting an elliptic Weyl cocycle to a normalizer cocycle, through the
  vanishing of $H^2$ of an anisotropic torus) and
  `NormalizerCocycleRealizationStatement` (realizing a normalizer cocycle of
  the simply connected cover by a new maximal torus, through the vanishing of
  $H^1$ of simply connected groups);
- `NormalizerCocycleRealizationReductionProof.normalizerCocycleRealizationReduction`
  proves [`NormalizerCocycleRealizationReductionStatement`](NormalizerCocycleRealizationReduction.md):
  `NormalizerCocycleRealizationStatement` follows from
  `PreimageTorusCentralizerStatement`;
- `NormalizerCocycleLift.normalizerCocycleLift` proves
  [`NormalizerCocycleLiftStatement`](NormalizerCocycleLift.md);
- `GroupScheme.AlgebraicFundamentalGroup.preimageTorusCentralizer` proves
  [`PreimageTorusCentralizerStatement`](../../GroupScheme/AlgebraicFundamentalGroupPreimageCentralizer.md)
  (the centralizer of the inverse image of a maximal torus in the simply
  connected cover is that inverse image).

The theorem applies `localEllipticTorusReduction` to `scTorusRootDatum`, to
`weylTwistRealizationReduction` applied to `normalizerCocycleLift` and to
`normalizerCocycleRealizationReduction` of `preimageTorusCentralizer`, and to
`ellipticWeylTwist`; it uses no other hypothesis.
