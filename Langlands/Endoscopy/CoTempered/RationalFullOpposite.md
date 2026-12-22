# Full opposite induction on two exchanged supports

Let $K$ be open of index two in $G$, with outside involution $\epsilon$.
Take two parabolic decompositions $R,Q$ with common Levi $M$ and radicals
in $K$. `OppositeChart` tests their intersections with $K$ against a
standard parabolic and its opposite in a rational realization of $K$,
including the Levi and both radicals. Its `data` uses the restricted
decompositions themselves. We assume the connected comparison
`RationalAubertOppositeInductionStatement` corresponding to AGIKMS,
Theorem B.2.3(5), and matching of the terminal families with the
respective rational charts.

Write $T_G$ for the full signed terminal functor of §§B.4–B.5 at degree
$r-t$, where $r$ counts the simple roots of the ambient chart. The rank
$t$ is tested on the connected induction of the first coefficient.
Write $I_R,I_Q$ for full normalized induction.

* If $M\le K$, `insideIso` gives $T_G I_R\simeq I_Q D_M$ on the full
  subcategory `insideRank` of finite-length coefficients satisfying this
  test. Here $D_M$ is the rational Aubert functor in the induced Levi
  realization. On the first support the map is `terminalOpposite`.
  Extension by zero and the outside action supply the two supports, and
  `oppositeInside_natural` proves naturality for all coefficient maps.
* Suppose $\epsilon\in M$ and the restriction of the coefficient $A$ is
  a pair exchanged by $\epsilon$, with first constituent $B$ of finite
  length and rank $l$. Write $T_M$ for the signed terminal functor at
  degree $s-l$, using the Levi chart's own root count $s$.
  `pairIso` gives $T_G I_R A\simeq I_Q T_M A$ for any family of such
  pairs with maps preserving the specified first inclusions. The two
  ranks in `pairRank` concern $B$ and its connected induction. The
  identification of $M\cap K$ inside $K$ with the same subgroup inside
  $M$ is `leviIntersection`. Pulling back `terminalOppositeTerminal`
  along the first-constituent family supplies the connected natural
  isomorphism used by `oppositePairIso`.
* For irreducible $A$ with reducible restriction, `restrictionIso` applies
  this construction objectwise starting from any nonzero proper
  subrepresentation of that restriction satisfying the rank and length
  tests. Its translate provides the complementary summand.

These are the exchanged-support cases of Appendix B.3. Equivariance on
the second support is imposed by translating the map on the first, using
the actual signed actions. The argument does not settle the choice of
extension when the restriction is irreducible.
