# Restricting an automorphic character to the central units

The module `Langlands.Stabilization.Geometric.CentralUnitCharacterProof` proves
`CentralUnitCharacterStatement` (module `CentralUnitCharacter`) as the theorem
`centralUnitCharacter`.

## The statement

J. Arthur, *A stable trace formula I. General expansions*, J. Inst. Math. Jussieu 1 (2002),
§2, pp. 29–30 of the author's version (`arthur-stable-trace-formula-I`), around (2.6): the
integral of $\zeta$ over $Z_{S,o}\backslash Z_S^1$ there requires $\zeta_S$ to be trivial on
$Z_{S,o}=Z(F)\cap Z_S Z(\mathfrak o^S)$. Let $F$ be a number field, $G$ a global $K$-group, $Z$ its common central
torus and $\zeta$ an automorphic character of $Z(\mathbb A)$, trivial on $Z(F)$. Suppose the
finite set $S$ of places contains every archimedean place and, for every $v\notin S$, $\zeta_v$
is trivial on the elements of $Z(F_v)$ lying in compact subgroups
(`ζ.TrivialOnBoundedOutside S`). Fix a component $i$ and levels $K$ hyperspecial outside $S$
(`Descent.HyperspecialOutside S K`). If $z\in Z(F)$ and the image of $z$ in the component lies
in $K_v$ for every $v\notin S$ (`z ∈ Descent.centralUnits S (Z.embed i) K`), then
$\zeta_S(z_S)=\prod_{v\in S}\zeta_v(z_v)=1$.

## The proof

Let $a$ be the diagonal adelic point of $z$.

1. `GlobalCentralTorus.toPlacePoints_rationalAt`: the local model of $z$ at $v\in S$, read in
   the completion $F_v$, is the $v$-coordinate $a_v$. Hence $\zeta_S(z_S)=\prod_{v\in S}\zeta_v(a_v)$.
2. `GlobalCentralTorus.atPlace_rational_mem_compact_of_centralUnits`: for every $v\notin S$, the
   coordinate $a_v$ lies in a compact subgroup of $Z(F_v)$. Such a $v$ is finite, since $S$
   contains every archimedean place, so hyperspeciality makes $K_v$ compact
   (`Descent.IsHyperspecial.maximalCompact`). The map $Z(F_v)\to G_i(F_v)$ is a closed embedding
   because $Z\to G_i$ is a closed immersion (`GroupScheme.isClosedEmbedding_affinePointsTarget`),
   so the preimage of $K_v$ is a compact subgroup of $Z(F_v)$. It contains $a_v$: by the naturality
   of diagonal points `affinePointsTarget_atPlace_rational`, the image of $a_v$ is the
   $v$-coordinate of the diagonal point of the image of $z$, which lies in $K_v$ by the central
   unit condition.
3. `GlobalCentralTorus.Character.prod_atPlace_eq_one`: if $\zeta(a)=1$ and every $a_v$ with
   $v\notin S$ lies in a compact subgroup, on which $\zeta_v$ is then trivial, then
   $\prod_{v\in S}\zeta_v(a_v)=1$. Its proof uses the truncations of $a$, which tend to $a$
   (`AdelicGroupPoints.tendsto_truncate`): by `GlobalCentralTorus.Character.character_truncate`,
   $\zeta$ of the truncation to a finite set $s\supseteq S$ is $\prod_{v\in s}\zeta_v(a_v)$, which
   equals $\prod_{v\in S}\zeta_v(a_v)$, and continuity of $\zeta$ identifies this constant with
   $\zeta(a)$. Here $\zeta(a)=1$ because $\zeta$ is trivial on $Z(F)$ (`ζ.principal`).

The four results `GlobalCentralTorus.Character.character_truncate`,
`GlobalCentralTorus.Character.prod_atPlace_eq_one`, `GlobalCentralTorus.toPlacePoints_rationalAt`
and `affinePointsTarget_atPlace_rational` are imported from the module
`CentralCharacterConventionProof`, where they serve the proof of Arthur's central character
convention.

## Declarations

- `GlobalCentralTorus.atPlace_rational_mem_compact_of_centralUnits`: step 2.
- `GlobalCentralTorus.onPlaces_rationalAt_centralUnits`: the identity
  `ζ.onPlaces S (Z.rationalAt S z) = 1`, combining steps 1–3.
- `centralUnitCharacter : CentralUnitCharacterStatement`.
