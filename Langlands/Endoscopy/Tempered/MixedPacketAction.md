# The generic action for a mixed inducing packet

`Langlands.Endoscopy.Tempered.mixedPacketAction` proves
[`MixedPacketActionStatement`](MixedPacketActionStatement.md). The proof
compares the two factors of a Whittaker functional separately. This lets
us use the residual functional equation for every component label on a
connected group, even when the label has odd determinant parity.

## The residual parameter and the endpoint

Let $x$ be the presented tempered key, $p$ the proper induction and
$y=p.\mathrm{residual}$. By `ProperInduction.tempered_factors`, $y$ is
tempered and every GL block has Arthur dimension one. The strict bounds
`smaller` and `gl_smaller` put $y$ and the GL dimensions below the
ambient degree. Thus the lower hypothesis applies at $y$, giving paired
labels and multiplicity freeness. We retain its ECR2 clause on the whole
specified range of smaller keys. `PacketTable.sArthur_eq_zero` gives the
vanishing of the residual Arthur element.

Write $Q$ for the residual packet, $\rho_j$ for the model of occurrence
$j$, $q_j=\langle s,j\rangle$ and $\varepsilon$ for `OrderedSwap.shift`.
At split $O(0)$ the packet is nonempty by hypothesis. The sum of the
block dimensions is zero. Each coordinate of $s$ would index a block of
positive dimension in this sum, so there are no coordinates and $s=0$.
Consequently $q_j=1$. The point group is trivial by `TrivialEndpoint`,
so $q_j\rho_j(\varepsilon)$ is the identity. This case needs no reflection.

## Detection and the two counts

Away from split $O(0)$, take the generic member of the connected
selection. Its tag occurs in some full restriction by the coverage
condition, giving a full occurrence. In even orthogonal type, combine the
determinant action, `localIndependence`, `splitComponentTests` and the
chosen reflection to obtain `ResidualComponent`. In other types the shift
is the identity and the first branch of `ResidualComponent` applies.

If $\varepsilon\ne 1$, the definition of the shift forces even orthogonal
type and $s\notin A^+$, where $A^+$ is the determinant kernel. The only
even orthogonal index of degree zero is split $O(0)$, already excluded.
Here $\varepsilon$ is the reflection, so $\varepsilon^2=1$.
[`exteriorRestriction`](ExteriorRestriction.md) transfers the bound of
one on connected Whittaker dimensions to the full models. Apply
[`Outer.packetDetection`](../Outer/PacketDetectionProof.md) with the
family of all labels of $Q$. Each symplectic test has value one at a
single occurrence and zero elsewhere. Its stable sum is one because the
Arthur element is zero and the symplectic index is one. The full test
reads the trace on a space of dimension at most one, hence gives the
scalar of precomposition on a line and vanishes on a zero space. This
yields `DetectsOuterGeneric` without prescribing the scalar on a line.

Use this detection and injectivity of the full pairing in the outside case
to apply
[`signedResidualPacket`](SignedResidualPacketProof.md). Its direct
functional equation gives
$$
 \ell\circ(q_j\rho_j(\varepsilon))=\ell
$$
for every residual Whittaker functional $\ell$. For every nonzero even
orthogonal group, [`ResidualCount.packetCount`](ResidualWhittakerCount.md)
applied to the same selection and the connected multiplicity bound gives
finite dimensionality and a sum of dimensions equal to two. The assertion
about **two distinct occurrences** needs the outside condition. When
$s\notin A^+$ the first branch of `SignedResidualGeneric` would imply
$s\in A^+$. The second gives detection and two distinct occurrences whose
indices exhaust exactly the nonzero spaces.

## The two operators on the inducing space

Multiplicity freeness makes equal labels come from the same occurrence,
so their pairings agree. Apply `mixedTransferAction` with this fact, the
residual component data away from split $O(0)$, the trivial endpoint
hypothesis and the given cycle comparison. It supplies determinant
compatibility, residual naturality and the unrestricted product trace
$$
 \operatorname{trace}(T,\varepsilon;f,h)=\Phi(f)D_Q(s,h).
$$
For $c=Q.\mathrm{toSupport}(j)$, the shifted extension and the operator
with the residual shift removed are respectively
$$
 A_c=q_j(U\otimes\rho_j(\varepsilon)),\qquad
 \mathrm{original}(T,\varepsilon,c)=q_j(U\otimes 1).
$$
Here $U$ acts on the entire GL product.

Let $\Omega$ be an inducing form for a subgroup realizing the two
character axes. For fixed $y'$ the map $v\mapsto\Omega(v\otimes y')$
is a GL Whittaker functional by the first axis. For fixed $v$ the second
axis makes $y'\mapsto\Omega(v\otimes y')$ a residual Whittaker functional.
By GL invariance and the residual equation, in that order,
$$
 \Omega(A_c(v\otimes y'))
 =q_j\Omega(v\otimes\rho_j(\varepsilon)y')
 =\Omega(v\otimes y').
$$
Tensor extensionality proves $\Omega\circ A_c=\Omega$. Since the paired
label has $q_j^2=1$, multiplying by $q_j$ gives
$\Omega\circ(U\otimes\rho_j(\varepsilon))=q_j\Omega$.

## Connected restriction and the coefficient

Apply `mixedGenericActionFromOperators` to residual naturality, the
shifted operator formula and invariance on every subgroup realizing the
axes. In the measured Levi chart it gives one operator $E_c$ per connected
tag, compatible with every intertwiner into each restricted full model.
For each full occurrence, the trace on the pulled-back test extended by
zero is the sum of the traces of the $E_c$ over the given splitting.
Repeated tags contribute once per summand. Every connected inducing
Whittaker form is fixed.

Under the stated open cell, rank, smoothness and Jacquet value hypotheses,
the comparison of Jacquet forms combines with the normalized Whittaker
equation to give `FixesGeneric`. With admissibility and the separate
hypothesis that exactly one inducing tag $c_0$ has generic induction,
the diagonal trace expansion has a unique generic occurrence over $c_0$.
Its coefficient and the sum of generic coefficients are both one. The
residual dimension count alone makes no uniqueness assertion about the
chosen connected tags.
