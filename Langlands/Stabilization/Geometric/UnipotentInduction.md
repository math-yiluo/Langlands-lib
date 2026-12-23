# The identity part under induction from a Levi subgroup

`Langlands.Stabilization.Geometric.UnipotentInductionStatement` describes
how the common central torus detects unipotent support in Levi induction.
In a coefficient case at $V$ there is exactly one stable semisimple part
containing an identity class modulo this torus.

For an induction $I$ from $M$ to $G$, `LeviInduction.MatchesParts` relates
stable semisimple parts $p_M,p_G$. There must be a class in each part and
one representative of each class such that, at every place of $V$, the
image of the first representative under the specified local Levi embedding
is geometrically conjugate to the second. Central lifts and component tags
are part of the choice of representatives. For such a pair, $p_M$ is the
identity part if and only if $p_G$ is.

`LeviInduction.SemisimpleSupport` requires this matching whenever the
projection of an induced ordinary basis element to the target part is
nonzero. This is an extra hypothesis on induction. The abstract evaluation
identity for constant terms in `LeviInduction` does not specify how the
constant term uses the embedding of group schemes.

Consider an enlarged level at $S$ with `EllipticInputs` for the full group
and each proper Levi. Assume `SemisimpleSupport` for every proper Levi at
$V$. For the identity part $p$ of $G$ at $V$ the conclusion gives the
following two assertions.

* `X.IdentityParts p` is inhabited. This includes detection of unipotence
  in the source of each nonzero projection to $p$, and the identity
  product condition for all groups at the enlarged level.
* Every unipotent source index induces with zero projection to every
  target part other than $p$.

This is a consequence of the geometry of the central embeddings for the
induced terms of Arthur, *A stable trace formula. I. General expansions*,
§1 (1.7)–(1.9) and §2, pp. 30–33. The local Levi map is a closed immersion
and identifies the two embedded tori. Geometric conjugacy preserves
membership in the common torus by `GeometricallyConjugate.eq_embed_iff`.
The enlarged product assertion uses `UnipotentProductSupportStatement`.
