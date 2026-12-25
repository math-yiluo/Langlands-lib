# The sum over endoscopic data at a Hecke level: proof

`Langlands.Stabilization.Global.heckeSum` proves
[`HeckeSumStatement`](HeckeSystem.md) for all universe levels. This is the
addition step in Arthur, *The Endoscopic Classification of Representations*,
§3.3, pp. 141–143. The expansions of the stable distributions of the separate
data, transported to the ambient group, are added with the coefficients
$\iota_e$. This yields the expansion of the sum (3.3.7) and the coefficient
formulas (3.3.6) and (3.3.8)–(3.3.10). The statements
`HeckeLevelsStatement`, `HeckeDescentStatement` and `HeckeTermStatement` are
hypotheses of the target. The proof applies them as hypotheses and uses no
other result about Hecke expansions.

Fix an ambient stage $X$ and a system $B$ with index type $E$. Assume
`B.Admissible`, and assume that the ambient levels $S\supseteq V_X$ are closed
under spherical convolution. Fix a linear form $I$ on the ambient tests with
`B.Total I L`, and a stable expansion $(L_e,P'_e,A'_e)$ for every $e$
(`HeckeStage.StableExpansion`). Write $\mathrm{act}(S)$ for the finite set
`B.active S`.

## Matching representatives at a level

`HeckeSystem.exists_levelMatching` gives the first conjunct. Let
$S\supseteq V_X$ and let $f$ be a test at level $S$. Since $f$ lies in
`X.D.space` it has a Hecke bound $b$. For $e\in\mathrm{act}(S)$, the clause
`transfer` of `HeckeMatching.AtLevel S` (provided by `Admissible.level`)
applies to $b$. It gives a test $g_e$ at level $S$ matching $f$. For
$e\notin\mathrm{act}(S)$ take $g_e=0$. Its stable orbital evaluation is $0$ by
linearity, and `Admissible.inactive` says that the transferred orbital
evaluation of $f$ vanishes, so $f$ and $0$ match. A choice for each $e$ gives
the family $(g_e)_{e\in E}$.

## The level expansion

Let $S\supseteq V_X$ and $e\in\mathrm{act}(S)$. Then `HeckeTermStatement`
applies to the matching `B.M e` at $S$, with inputs `Admissible.lifts`,
`Admissible.level`, the closure under convolution and the stable expansion of
$L_e$. The existence part of its second conclusion gives a linear map
$R_{S,e}$ from the ambient level to finitely supported functions on
`X.U.CAAt X.D S` satisfying `HeckeMatching.Term S (L e) (P' e) (A' e)`. The
proof chooses such maps with `choose!`; their values for the remaining pairs
$(S,e)$ are never used. Define, for every $S$,
$$
P_S=\sum_{e\in\mathrm{act}(S)}\iota_e\,R_{S,e},\qquad
P_S(f)(a)=\sum_{e\in\mathrm{act}(S)}\iota_e\,R_{S,e}(f)(a).
$$
The four fields of `ExpandsAt X.V I P` hold as follows.

* `good` is `X.good`.
* `total`. Take matching representatives $g_e$ at level $S$ from the first
  conjunct. Summing components is additive and commutes with scalars
  (`Finsupp.sum_finsetSum_index`, `Finsupp.sum_smul_index`,
  `Finsupp.mul_sum`). Hence the sum of the components of $P_S(f)$ equals
  $\sum_{e}\iota_e$ times the sum of the components of $R_{S,e}(f)$. By the
  field `total` of `Term`, this equals $\sum_e\iota_e L_e(g_e)$. That is
  $I(f)$ by `Total`, applied to the tests $g_e$.
* `bound`. For a Hecke bound $b$, the field `bound` of `Term` gives a finite
  set $C_e$ for each $e\in\mathrm{act}(S)$. The union of these sets over
  $\mathrm{act}(S)$ contains the support of $P_S(f)$ for every $f$ with bound
  $b$ (`Finsupp.support_finsetSum`, `Finsupp.support_smul`).
* `eigen`. For a spherical test $h$, the closure hypothesis gives $u$ at
  level $S$ with $u=h*f$. By the field `eigen` of `Term`, every
  $R_{S,e}(u)(c)$ equals $\hat h(c)\,R_{S,e}(f)(c)$, where $\hat h(c)$ is the
  value of `transform h` at $c$. The factor $\hat h(c)$ comes out of the sum.

## The global expansion

`HeckeDescentStatement` applies, with `HeckeLevelsStatement`, the compatibility
`X.levels` and this level expansion. The existence part of its third
conclusion gives $A$ with `Expands X.V I P A`. Its other conclusions are not
used.

## The coefficient identities

`LevelIdentity`. Let $g_e$ be level representatives that match $f$ for
$e\in\mathrm{act}(S)$. The field `level` of `Term` gives
$R_{S,e}(f)(a)=$ `levelTerm` $(P'_e(S)(g_e))(a)$, and substituting into the
formula for $P_S(f)(a)$ gives the identity.

`ClassIdentity`, by `HeckeSystem.classIdentity_of_terms` for an arbitrary
map $q$ on `X.U.CA X.D`. By the field `group` of `Expands`, $A(f)$ is the
pushforward of $P_S(f)$ along `classOf`. Pushforward along a map is additive
and commutes with scalars, and the pushforward along a composite is the
composite of the pushforwards (`Finsupp.mapDomain_finsetSum`,
`Finsupp.mapDomain_smul`, `Finsupp.mapDomain_comp`). So the pushforward of
$A(f)$ along $q$ is $\sum_e\iota_e$ times the pushforward along $q$ of the
pushforward of $R_{S,e}(f)$ along `classOf`. For any $g_e$ in the full
auxiliary space matching $f$, the field `group` of `Term` identifies the
latter with `classTerm id` $(A'_e(g_e))$. Pushing that forward along $q$
gives `classTerm q` $(A'_e(g_e))$, again by composing pushforwards. The lemma
is universe polymorphic in the target of $q$. It therefore gives both the case
$q=\mathrm{id}$ and the case of arbitrary $q$ in the statement.

The proof does not use the uniqueness assertions of `HeckeTermStatement` and
`HeckeDescentStatement`, or the first conclusion of `HeckeTermStatement`.
`HeckeLevelsStatement` enters only as the input of `HeckeDescentStatement`.
