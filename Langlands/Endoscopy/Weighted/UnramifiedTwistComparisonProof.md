# Comparing the two intersected hyperspecial models

`Langlands.Endoscopy.Weighted.unramifiedTwistComparison` proves
[`UnramifiedTwistComparisonStatement`](UnramifiedTwistComparison.md).
Write $K=F^{\mathrm{sep}}$, $L=F^{\mathrm{nr}}\subseteq K$, and $U_M$
for `unramifiedUnit M`, the image of the integral points over $L$ in
$G(K)$. Let $i:D\to G$ and $j:H\to G$ be the given neutral fixed groups
at $\eta$ and $\xi=y\eta y^{-1}$. In the right conjugation convention
of `TwistedSpace`, the latter point is `B.conj y⁻¹ T.base`.

## Descending the corrected conjugation

[Alignment](UnramifiedTwistAlignment.md) gives $d\in i(D(K))$ such that
$k=yd\in U_M$, $k\eta k^{-1}=\xi$, and $\sigma(k)^{-1}k$ belongs to the
$\eta$-fixed center for every $\sigma\in\operatorname{Gal}(K/F)$. In
particular $k$ belongs to the twist locus, since the fixed center is
contained in `T.I`. We retain this same $d$ throughout the comparison.

In `descend_inner`, `baseChangeCoeffEquiv` identifies $k$ with a section
of $G_K$. Under the canonical descent isomorphism, the section pulled
back by $\sigma$ corresponds to $\sigma(k)$ by `descentBasePoint_fst`.
Thus [`descentBasePoint_innerIso`](../../GroupScheme/Torus/FrobeniusConjugate.md)
transports its inner automorphism to conjugation by $\sigma(k)$.
Centrality of $\sigma(k)^{-1}k$ implies
$\sigma(k)x\sigma(k)^{-1}=kxk^{-1}$ for every $x\in G(K)$.

Since $F$ has characteristic zero, $K$ is algebraically closed. Smoothness
makes $G_K$ reduced and locally of finite type, and affineness gives
separatedness. Hence [`hom_ext_rationalPoints`](../../GroupScheme/SchemeActionRationalPoints.md)
gives equality of the two scheme automorphisms. This is the compatibility
needed for [`Descent.GaloisHom.iso`](../../GroupScheme/Descent/GaloisHom.md).
Its recovery theorem gives an isomorphism $c:G\to G$ over $F$ acting on
$G(K)$ by $x\mapsto kxk^{-1}$. Only centrality in $G$ is used here.

## Identifying the neutral fixed groups

`intersected_at` applies [`transportedTwist`](TransportedTwistProof.md)
at a transporter with integral target. Its automorphism and the supplied
one act identically on $G(K)$. The lemma `ext_geometric` proves equality
first over $K$ by the same point criterion and then over $F$ by faithful
pullback. Consequently the supplied automorphism extends to the model
and its $m$-th power is the identity. With the given positivity and
coprimality of $m$ and `WaldspurgerGroupBound`,
[`integralFixed`](IntegralFixedProof.md) gives a reductive model with a
closed inclusion into $M$ and the rational intersection equality.
[`unramifiedUnit_eq_comap`](GeometricFixedCosetProof.md) gives the
unramified intersection equality for that very inclusion.

Apply this argument at $1$ and $k$, giving models $N$ of $D$ and $P$ of
$H$. Both generic inclusions are closed, both groups are connected
reductive, and the geometric image comparison from `transportedTwist`
at $k$ reads

$$
j(H(K))=k\,i(D(K))\,k^{-1}=(c\circ i)(D(K)).
$$

In `range_le`, each containment on $K$-points gives containment of the
range subgroup functors over $K$ by
[`range_le_of_algClosed_points`](../../GroupScheme/Absolute/RationalSubgroupContainment.md).
The source in each direction is smooth, and the opposite inclusion is
closed. The fpqc reflection lemma
[`le_range_of_baseChange_le`](../../GroupScheme/SubgroupFunctor/FpqcDescent.md)
descends the containment to $F$. Thus $c\circ i$ and $j$ represent the
same subgroup functor. In `restrict_iso`, uniqueness of its representing
object gives $q:D\xrightarrow{\sim}H$ with $j\circ q=c\circ i$.

## Extending both isomorphisms

`extend_hom` converts preservation of the unramified subgroups inside
geometric points to preservation of integral points over $L$. Indeed,
naturality of `baseChangeCoeffEquiv` and of coefficient extension
identifies the two images in the target over $K$. The map from target
points over $L$ to those over $K$ is injective by
`GaloisPoint.relativeExtend_injective`. This gives the hypothesis of
[`IntegralModel.unramifiedSmoothHomExtension`](../../GroupScheme/IntegralModel/UnramifiedSmoothHomExtensionProof.md).
For an isomorphism preserving and reflecting membership, `extend_iso`
applies this argument in both directions. Reductivity supplies smoothness
of both models. Generic rigidity in
[`IntegralModel.Iso.ofHoms`](../../GroupScheme/IntegralModel/GenericRigidity.md)
makes the extensions inverse, and the inverse on geometric points proves
surjectivity on unramified units.

For $c$, membership is preserved and reflected because $k\in U_M$.
For $q$, `restricted_units` uses the two intersections and the commutative
square to obtain

$$
q(x)\in U_P \iff j(q(x))\in U_M \iff c(i(x))\in U_M
\iff i(x)\in U_M \iff x\in U_N.
$$

This gives the compatible model isomorphisms over $c$ and $q$ and the
image equality $q(U_N)=U_P$. Finally,
[`IntegralModel.Iso.map_integralPoints`](../../GroupScheme/IntegralModel/Iso.md)
for the isomorphism over $q$ gives the rational integral-point image
equality with the specified generic identifications.
