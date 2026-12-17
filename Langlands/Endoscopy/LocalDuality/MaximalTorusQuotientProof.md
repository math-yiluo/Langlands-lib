# The integral coroot kernel for a maximal torus

`Langlands.Endoscopy.LocalDuality.maximalTorusQuotient` proves
[`MaximalTorusQuotientStatement`](MaximalTorusQuotient.md) under its stated
premise `TorusFundamentalStatement`. Let $K$ be a separable closure of an
arbitrary field $F$ and $i:T\to G$ a maximal torus of a connected reductive
$F$-group. For every root datum $P$ of $i_K$, the map
`torusFundamentalMap` is surjective and its kernel in $X_*(T_K)$ is
$\operatorname{span}_{\mathbb Z}\{P.\mathrm{coroot}(r)\mid r\in I\}$.

## The cocharacter image of the cover

`AlgebraicFundamentalGroup.Choice.corootImage_eq_corootSpan` computes the
submodule used in any choice of presentation. Write $C\to D\to G$ for the
simply connected cover of the derived group followed by its inclusion.
The torus $T_{\mathrm{sc}}=C\times_G T$ has a projection $p$ to $T$.
The submodule `corootImage` is the image of $(p_K)_*$ on cocharacters.
`Choice.corootSpan_le_corootImage` gives the inclusion of the coroot span
in this image.

For the converse, apply `simplyConnectedDerivedCoverSplitTorus` after base
change to $K$. This gives maximal split tori $S_C$ and $S_D$ of $C_K$ and
$D_K$ with compatible maps
$$
S_C \xrightarrow{f} S_D \xrightarrow{e} T_K.
$$
All tori over $K$ split, so both tori are maximal. In `exists_preimage_iso`,
the inclusion of $S_C$ and the composite $e\circ f$ give a map
$w:S_C\to (T_{\mathrm{sc}})_K$ by the base-changed pullback property.
The first projection recovers the given maximal torus inclusion. Since
$(T_{\mathrm{sc}})_K$ is a closed torus of $C_K$, maximality makes $w$ an
isomorphism. The second projection gives $p_K\circ w=e\circ f$.

Choose a root datum $U$ of $S_D$ in $D_K$ by `rootDatumExistence`.
`IsCentralIsogeny.range_cocharacterMapInt_eq_corootSpan` identifies the
image of $f_*$ with the integral coroot span of $U$. Applying
`IsRootDatumOf.map_derived_corootSpan_eq_coweight_zero` to the identity
of $G_K$ and coweight zero identifies the image of this span under $e_*$
with the coroot span of $P$, since every root vanishes on zero. For any
cocharacter $\nu$ of $(T_{\mathrm{sc}})_K$, the cocharacter
$w^{-1}\circ\nu$ therefore witnesses that $(p_K)_*\nu$ lies in the
coroot span of $P$. This integral calculation retains any torsion in the
quotient.

## Passing to the given map

`torusFundamentalMap_surjective` gives surjectivity. For the kernel, let
$b$ be `chosenChoice` and replace its torus and inclusion by $T$ and $i$
to obtain $a$. Applying `TorusFundamentalStatement` to the identity of $T$
expresses the given linear map as the quotient projection at $a$ followed
by the comparison from $a$ to $b$. The comparison is bijective by
`algebraicFundamentalGroupComparison`, so composition preserves the kernel.
`Submodule.ker_mkQ` gives the kernel of the projection as `a.corootImage K`,
which the preceding calculation identifies with `P.corootSpan ℤ`.
