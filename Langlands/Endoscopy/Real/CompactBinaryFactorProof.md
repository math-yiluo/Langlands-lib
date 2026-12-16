# The unique perfect pairing for compact binary twists

`Langlands.Endoscopy.Real.compactBinaryFactor` proves
[`CompactBinaryFactorStatement`](CompactBinaryFactorStatement.md). The single-coset
absolute factor is $1$ on the trivial twist and the normalized dual sign on the
negative twist, independently of the circle point.

## Constructing the pairing

Write $G$ for `EllipticCohomology.H1 0`, $D$ for `CompactBinary.Dual.H1`
and $\mu_2$ for `Dual.fixed`. For a group $A$, write $A^*$ for its group of
characters with values in $\mathbb C^\times$. By `realEllipticCohomology` and
`twistClass_bijective`, the map $c=\mathrm{twistClass}$ identifies
$\mathbb Z^\times$ with $G$. Precomposing a geometric character with $c$ and
applying `evaluateNegative_bijective` gives the isomorphism `negativeEval`
$$
E:G^*\longrightarrow\mu_2,\qquad E(\xi)=\xi(c(-1)).
$$
The first part of `compactBinaryDual` identifies $D$ with $\mu_2$ by the sign
map $s$. Thus `character` is the isomorphism $C=E^{-1}\circ s:D\to G^*$.
Flipping it gives the bicharacter $P(x,k)=C(k)(x)$.

The map $D\to G^*$ of this pairing is $C$ itself. For the other direction,
$G$ is finite since $c$ is surjective, and its exponent is nonzero in
$\mathbb C$. Mathlib's `CommGroup.monoidHomMonoidHomEquiv` in the inverse
direction identifies $G$ with $G^{**}$ by evaluation. Precomposition with $C$
is an isomorphism $G^{**}\to D^*$. The composite sends $x$ to
$k\mapsto C(k)(x)$, which completes `character_perfect`.

## Uniqueness and the factor

For any perfect pairing $Q$, the composite $E\circ Q^{\mathrm{flip}}$ is an
isomorphism $D\to\mu_2$. Like $s$, it sends the identity to $1$. Injectivity
excludes $1$ at every other class, leaving only $-1$ by `Dual.mem_fixed_iff`.
Thus `negative_eval` gives $Q(c(-1),k)=s(k)$ for all $k$. Injectivity of $E$
now gives $Q^{\mathrm{flip}}=C$, hence $Q=P$.

For $z=1$, `absolute_trivial` applies to every pairing. For $z=-1$,
`invariant_eq` identifies the geometric class at every circle point $t$ with
$c(-1)$. The definition of `absolute` therefore gives
$$
\Delta_Q(-1,t;k)=Q(c(-1),k)^{-1}=s(k)^{-1}=s(k),
$$
since $s(k)^2=1$. These cases exhaust $\mathbb Z^\times$.

## Normalization and scope

The reciprocal in `absolute` comes from Kaletha, *On the local Langlands
conjectures for disconnected groups*, (4.9.2) on p. 26 and (4.10.1) on p. 28.
The perfect pairing is modeled on (5.2.1) on p. 38 for $Z=1$
(`kaletha-disconnected-2210-02519-v2`, SHA-256
`8222d475faaccf2df5f3b2e5ba29d35e575feb6558c5e5d5ca93b00719270986`).
AGIKMS, Appendix E.1, pp. 195–197 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`),
uses the trivial rigid inner form. The calculation here retains both pure
twists of the compact binary torus and uses only its two cohomology groups
and the specialized formula on the statement page.
