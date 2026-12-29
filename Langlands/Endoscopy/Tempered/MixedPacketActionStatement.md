# Generic action from the residual packet for a mixed Levi

`MixedPacketActionStatement` is a conditional comparison for the tempered
induction in AGIKMS, [*Local intertwining relations and co-tempered
A-packets of classical groups*](https://arxiv.org/abs/2410.13504v3),
Appendix D.2, pp. 181–182. It separates the operator normalization of
Theorem 1.8.1(1), p. 27, from the check by the defining character identity
in Lemma 6.3.1, pp. 106–107. The generality here comes from using the
whole GL product of a `ProperInduction`. There is no individual
self-duality condition on its slots.

## Residual hypotheses

Take a presented tempered key and its presented residual key $y$.
Assume paired labels, multiplicity freeness and ECR2 for tempered keys on
the residual group strictly smaller than the ambient group. Use the shift
$\epsilon$ specified by `OrderedSwap.shift` for $s$. It is the designated
reflection on the outside component of a nonzero even orthogonal group
and the identity otherwise.

`MixedLevi.ResidualData` asks for a connected selection as in
[`ResidualSelection`](SignedResidualPacketStatement.md) away from split
$O(0)$. The selection meets every full restriction and has a unique generic
member with trivial connected label. For a nonzero even orthogonal group
one also needs the determinant action and Whittaker multiplicity at most one
on irreducible admissible connected representations. For an outside
representative one needs injectivity of the full pairing and
`MixedLevi.OuterTests`. This last input is a supported test matching a
single tensor. Its two symplectic factors have zero Arthur element and
each character family evaluates to one at a single occurrence and zero
elsewhere. The full test evaluates to the trace of the involution on each
Whittaker space. Preservation of the datum is part of this input. The
sign of the involution on a line is unspecified. At split $O(0)$ assume
nonemptiness of the packet and the trivial point-group convention.

## Claims

The residual key is smaller and tempered with zero Arthur element. Each
GL block has strictly smaller degree and Arthur dimension one. The
residual packet is nonempty. On every residual Whittaker form the operator
$\langle s,b\rangle\pi_b(\epsilon)$ acts trivially by precomposition.
There is no determinant restriction on $s$ for a connected group. In
positive even orthogonal degree the full Whittaker spaces are finite
dimensional with sum of dimensions two. In the outside case one obtains
`DetectsOuterGeneric` and exactly two generic full occurrences.

Suppose now that the lift acts by a periodic GL automorphism and conjugation
by $\epsilon$ on the residual factor. Assume ordered image and lifting,
ordered residual geometry and the cycle comparison of
[`MixedTransferActionStatement`](MixedTransferActionStatement.md), including
the full point normalization. For the given GL extension $U$, the theorem
identifies the product trace and the actual operator on each inducing class.
At occurrence $b$ this operator is
$\langle s,b\rangle (U\otimes\pi_b(\epsilon))$. Removing the residual
shift gives $\langle s,b\rangle (U\otimes 1)$.

If $U$ fixes the GL Whittaker forms, the paired operator fixes every
inducing form on a subgroup realizing the two character axes. The tensor
$U\otimes\pi_b(\epsilon)$ alone acts on those forms by the sign
$\langle s,b\rangle$. The conclusion on a measured connected Levi chart
is the per-occurrence trace on tests extended by zero, summing over the
given splitting with repetitions. The descended operators preserve all
connected inducing forms. Under the stated Jacquet cell, dimension,
smoothness and Whittaker equation hypotheses the induced maps satisfy
`FixesGeneric`. With admissibility and a unique inducing index whose
induction has a Whittaker model, the diagonal expansion has a unique
generic occurrence of coefficient one. This last uniqueness hypothesis
concerns the given connected family. The full residual count alone does
not assert it for an arbitrary tagging of the splitting.
