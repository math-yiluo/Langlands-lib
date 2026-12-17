# Equivariance of Arthur truncation under compatible automorphisms

`Langlands.Endoscopy.Truncation.equivariance` proves
[`EquivarianceStatement`](Equivariance.md). Write $A=G(\mathbb A_F)$, $\Gamma$
for the image of $G(F)$ in $A$, $\Delta$ for the simple relative roots, $H_0$ for
the height and $\widehat\tau$ for the cutoff. The proof first establishes the
comparison for an arbitrary topological group automorphism $b$ of $A$ with the
geometric properties it needs, and then specializes to $b$ induced by a
compatible automorphism and to the identity.

## Coset sums

`cosetSum J p φ x` is the inner sum of the truncation over the rational cosets
$P_J(F)\backslash G(F)$,
$$
\sum_{\delta}\varphi_{P_J}(\delta x)\,\widehat\tau_J\bigl(H_0(\delta x)-p\bigr),
$$
with $\delta$ the chosen representative of each coset, and `truncation_eq_sum`
records, by definition, that the truncation $\Lambda^p\varphi(x)$ is the sum over
$S\subseteq\Delta$ of $(-1)^{|\Delta|-|S|}$ times the coset sum for $S$.

`cosetSum_transport` compares the coset sums at $J$ and $\sigma J$. Its
hypotheses are: $\sigma\Delta=\Delta$; $H_0(by)=wH_0(y)$;
$\widehat\tau_{\sigma J}(wv)=\widehat\tau_J(v)$; $b$ preserves $\Gamma$ in both
directions; an equivalence $c$ of the coset spaces sending the class of $\delta$
to the class of $b(\delta)$; a left $\Gamma$-invariant $g$; and the termwise
relation $f_{P_J}(\delta x)=c_0\,g_{P_{\sigma J}}(b(\delta x))$ for
$\delta\in\Gamma$. The sum is reindexed along $c$ by `Equiv.tsum_eq` and the
constant $c_0$ is pulled out by `tsum_mul_left`. For a coset $q$ with chosen
representative $\delta$, let $\delta'$ be the chosen representative of $c(q)$.
Since $c(q)$ is also the class of $b(\delta)$, `Quotient.exact` and
`QuotientGroup.rightRel_apply` put $r=b(\delta)\delta'^{-1}$ in the rational
parabolic subgroup at $\sigma J$. As $r\,\delta' b(x)=b(\delta x)$,
`Idempotence.truncationKernel_parabolicRational_mul` evaluates the target
summand at $b(\delta x)$ instead of $\delta' b(x)$. The cutoff then matches
because
$$
H_0(b(\delta x))-wp=w\bigl(H_0(\delta x)-p\bigr)
\quad\text{and}\quad
\widehat\tau_{\sigma J}(wv)=\widehat\tau_J(v).
$$

`truncation_transport` reindexes the outer sum by `Finset.sum_equiv` along
$S\mapsto\sigma(S)$ (`Equiv.finsetCongr`). Since $\sigma$ is injective and
$\sigma\Delta=\Delta$, $S\subseteq\Delta$ exactly when $\sigma S\subseteq\Delta$
(`Set.image_subset_image_iff`); `Finset.card_map` keeps the sign, and
`Finset.coe_map` identifies the image with $\sigma S$. Applying
`cosetSum_transport` to each term gives
$$
\Lambda^p f(x)=c_0\,\Lambda^{wp}g(b x).
$$

## Right translation

`constantTerm_rightTranslate` and `hasConstantTerm_rightTranslate` show, by
associativity of multiplication, that the constant term of
$y\mapsto\varphi(yg)$ at $y$, and its convergence, are those of $\varphi$ at
$yg$. `truncation_rightTranslate` deduces
$\Lambda^p(R_g\varphi)(y)=\Lambda^p\varphi(yg)$ whenever $H_0(zg)=H_0(z)$ for all
$z$. `height_mul_mem` supplies this for $g\in K$ from
`IsIwasawaCompact.height_mul_right`.

## The comparison for a transporting automorphism

`equivariant_of_transports` proves `Equivariant` for any $b$ satisfying the
hypotheses of `truncation_transport` other than the coset equivalences and the
termwise relation, together with `TransportsPair i ν b J (σ '' J)` for every
$J\subseteq\Delta$. The preservation of $\Gamma$ by $b^{-1}$ follows from that by
$b$. By `RationalPullback.action_apply`, the function $U\varphi$ of the statement
is `weighted b ω a φ`, $y\mapsto\omega(b(ya))\varphi(b(ya))$.

The first component of `TransportsPair` provides the coset equivalences. Its
second component gives, for $\delta\in\Gamma$,
$$
(U\varphi)_{P_J}(\delta x)
=\omega(b(\delta x a))\,\varphi_{P_{\sigma J}}(b(\delta x a)),
$$
using the triviality of $\omega$ on the standard radical at $\sigma J$. Since
$b(\delta)\in\Gamma$ and $\omega$ is trivial on $\Gamma$,
$\omega(b(\delta xa))=\omega(b(xa))$; and by `constantTerm_rightTranslate` the
right side is $\omega(b(xa))$ times the constant term of
$R_{b(a)}\varphi:y\mapsto\varphi(y\,b(a))$ at $b(\delta x)$. Since $R_{b(a)}\varphi$
is left $\Gamma$-invariant, `truncation_transport` with $c_0=\omega(b(xa))$ gives
$$
\Lambda^p(U\varphi)(x)=\omega(b(xa))\,\Lambda^{wp}(R_{b(a)}\varphi)(bx).
$$

For $a\in K$ and any $z$, $z\,b(a)=b(b^{-1}(z)\,a)$, so
$$
H_0(z\,b(a))=wH_0(b^{-1}(z)\,a)=wH_0(b^{-1}(z))=H_0(z).
$$
`truncation_rightTranslate` then turns $\Lambda^{wp}(R_{b(a)}\varphi)(bx)$ into
$\Lambda^{wp}\varphi(b(xa))$, which is the formula
$\Lambda^p(U\varphi)=U(\Lambda^{wp}\varphi)$, and also the commutation when
$wp=p$.

Each `ConvergesAt` has two parts. Finiteness of the support of the cutoff is
`ArthurTruncation.truncationFiniteness`, which uses the genericity of $\nu$, at
the relevant parameter and point. Integrability of the constant terms of
$\varphi$ comes from `ArthurTruncation.hasConstantTerm_of_locallyBoundedInvariant`,
after `isLocallyBoundedInvariant_parabolic` restricts the invariance of
$\varphi$ from $\Gamma$ to each rational standard parabolic subgroup; for
$R_{b(a)}\varphi$ it follows by `hasConstantTerm_rightTranslate`. For $U\varphi$
it is the convergence part of the second component of `TransportsPair`.

## Compatible automorphisms and the identity

For a compatible automorphism $e$, `equivariant_of_compatible` takes $b$ to be
the action `adelicPointsIso F e` of $e$ on $A$. The fields of `Compatible` give
$\sigma\Delta=\Delta$, the height relation and the cutoff relation, and
`pairTransport`, the proof of
[`PairTransportStatement`](PairTransport.md) in
[`PairTransportProof`](PairTransportProof.md), gives the preservation of
$\Gamma$ and, from the matching of each pair $(J,\sigma J)$ in `Compatible`, the
transport `TransportsPair i ν b J (σ '' J)`.

For the identity, `adelicPointsIso_refl` shows that the identity automorphism of
$G$ acts on $A$ as the identity, and `compatible_refl` shows that it is
compatible with the identity maps $\sigma=\mathrm{id}$ and $w=\mathrm{id}$:
comap along the identity fixes each subgroup functor and the identity fixes each
subset of the character lattice. `equivariant_of_compatible` then gives the
second component of the statement.

The route is the one indicated by the statement's sources: Arthur, *An
introduction to the trace formula*, §13, (13.1), and Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. II, X.5.1.
