# Proof of the simple Tits comparison

`simpleTitsComparison` proves `SimpleTitsComparisonStatement` from
`Langlands.Endoscopy.TransferFactor.SimpleTitsComparison`. Write $p$ for
`d.toSplitPinning` and, for a simple root $a$, $X_a$ for the normalized root
parametrization `p.normalizedSimpleRootParametrizations a`. The canonical lift
`p.titsNormalizerPoint a` is the reflection representative of $X_a$: the product
$v_a\,u_a\,w_a$ of the unique pair of opposite factors $(v_a,w_a)$ around the
normalized point $u_a = X_a(1)$. The Lean proof follows this description of the
canonical lift. It does not compute in a rank-one matrix model.

## Normalized root homomorphisms

`standardEpsilon_toMul_eq` identifies `VectorGroup.standardEpsilon K` with the
unit tangent vector `PolynomialPoint.vectorTangent (fun _ => 1)` of the additive
line. The derivative conditions of `IsNormalizedRootHom` and of a normalized
root parametrization therefore agree. `isNormalizedRootHom_hom` shows that
`X.hom` is a normalized root homomorphism, and
`targetMapLinear_standardEpsilon` restates the derivative condition linearly.

`eq_hom_of_isNormalizedRootHom` shows that every normalized root homomorphism
$x$ for $a$ equals `X.hom`, in every characteristic. Torus equivariance puts the
image of $x$ in the root subgroup
(`MaximalSplitSubgroup.range_le_subgroup_of_isTorusEquivariant`), so $x$ factors
as $q$ followed by `X.hom`, through the representability of the root subgroup by
`X`. The factor $q$ is an endomorphism of the additive line that commutes with
the weight action of the root. By `Weighted.Facet.isCoordinateLinear_of_equivariant`
it is linear in the coordinate. Its derivative fixes the standard epsilon
vector, because $x$ and `X.hom` have the same derivative and the tangent map
of `X.hom` is injective. The vector `standardEpsilon` spans the Lie algebra
(`Weighted.Facet.exists_smul_standardEpsilon'`). Hence
`RelativeRoot.eq_id_of_coordinateLinear_of_targetMapLinear_eq_self` gives
$q = 1$. In particular `rootPoint_one_eq_unitPoint` gives $x(1) = u_a$.

## Rank-one comparison

`eq_titsNormalizerPoint_or` treats a point $n = x(1)\,y(-1)\,x(1)$ that
normalizes the torus. Here $x$ is normalized for $a$ and $y$ is torus
equivariant for $-a$. By the previous section $n = u\,v\,u$ with $u = u_a$ and
$v = y(-1)$, and $v$ lies in the root subgroup of $-a$.

* If $v = 1$, then $n = u^2$ normalizes the torus and lies in the root subgroup
  of $a$. `RelativeRoot.normalizer_eq_one_of_mul_opposite` gives $n = 1$. By
  additivity of the root point (`RootParametrization.rationalPoint_add`) this
  says $X_a(2) = 1$, so `rationalPoint_ne_one` forces $2 = 0$ in $K$.
* If $v \ne 1$, the pair $(u,u)$ consists of opposite factors around $v$ for
  the root $-a$. By `IsOppositeFactorPair.weylAction_eq_neg`, $n$ negates $-a$
  and hence $a$, and so does $n^{-1}$. By `RelativeRoot.normalizer_conj_mem`,
  $n^{-1}un$ lies in the root subgroup of $-a$. The group identity
  $v\,u\,(n^{-1}un) = n$ makes $(v, n^{-1}un)$ a pair of opposite factors
  around $u$ for the root $a$. Uniqueness of such pairs
  (`NormalizedRootParametrization.eq_oppositeFactorPair`) identifies it with
  $(v_a,w_a)$. Then `reflectionRepresentative_point` gives
  $n = v_a\,u_a\,w_a$, the canonical lift.

## Galois transport

`TransferFactor.basePoints_eq_baseChangeCoeffEquiv'` identifies `basePoints` with
`GaloisPointComparison.baseChangeCoeffEquiv`. With
`baseChangeCoeffEquiv_rationalConjugate`, `smul_basePoints` shows that the
action of $\sigma \in \operatorname{Aut}(K/F)$ on $G(K)$ corresponds to
coefficient conjugation `rationalConjugate` of rational points of the base
change. `root_galoisAction` shows that the Galois action on root indices
carries roots to their images under the Galois representation on characters
(`RootPairing.Hom.root_weightMap_apply`).

`smul_titsNormalizerPoint` applies
`NormalizedRootParametrization.reflectionRepresentative_rationalConjugate`. It
uses the identity isomorphism of the split torus, which presents the inclusion
of the torus as the base change of `d.inclusion`. It needs two more inputs.
The first is the root compatibility from `root_galoisAction`. The second is
the compatibility of the unit points: the second clause of
`IsRationalSplitting d` at $c = 1$ is applied to `(X a).hom` and `(X b).hom`,
which are normalized by `isNormalizedRootHom_hom`. With `smul_basePoints` and
the injectivity of `basePoints`, it shows that `rationalConjugate σ` carries
$u_a$ to $u_b$. The resulting equality of reflection representatives,
transported by `smul_basePoints`, is the Galois assertion.
