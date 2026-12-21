# Induction of a component coefficient across a central element

Let $H=G^\circ$ and $M$ be the zero Levi of a parabolic pair $P$. Let
$U$ be a normal subgroup containing $H$ and let $c$ be a compact Levi
element in $U$. Put $V=\ker(M\to G/U)$, so that $V=M\cap U$ inside $G$.

`IsComponentExtensionInduction` says that $M/V$ is finite and the
coefficient $\sigma$ on $M$ is isometrically equivalent to finite-index
induction from an action $\pi$ of $V$ on the space of $\tau$, a coefficient
for the component pair. The restriction along the component zero Levi
inclusion is $\tau$ and $\pi(c)=b\,\mathrm{id}$.

Suppose $G$ is of inner type, $G/U$ is finite and $\sigma$ is unitary.
`hasComponentCosetModel_of_extension` produces a coset resolution of
$\sigma$ with compact Levi representatives and scalar $b$. When $c$ is
central in $G$ and $U=H\cup Hc$, `scalarExtensionInduction_of_extension`
then gives the corresponding finite-index induction on $G$ from an
extension of the component parabolic induction at any imaginary parameter.

The construction uses the identity coordinate of finite-index induction.
First `HilbertRepresentation.inner_of_inductionEquiv` recovers unitarity
of $\pi$. If $a$ is the chosen representative of the trivial coset, the
identity-coordinate inclusion $J$ has sole nonzero possible entry
$\pi(a)x$. For $v\in V$, the translate of $Jx$ by $v$ is $J(\pi(v)x)$.
Thus the inner product of $\pi(av)x$ and $\pi(av)y$ is independent of
$v$. Taking $v=a^{-1}n$ and $v=a^{-1}$ gives the result for $n\in V$.

Next `exists_compactLevi_mul_component` supplies compact Levi
representatives for $G/U$. In particular $M\to G/U$ is surjective.
Use the resulting quotient isomorphism $M/V\simeq G/U$ to choose the
section for `exists_cosetResolution_of_inductionEquiv`, then reindex its
resolution back to $G/U$. The two intertwining identities and the scalar
on the included subspace follow from the formulas for $\pi$. Finally
`scalarExtensionInduction_of_componentCosetModel` transports this resolution
through normalized induction.
