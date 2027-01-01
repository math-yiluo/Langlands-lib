# Compact adjunction from separate convergence regions

This is a continuation argument for the unnormalized operators underlying
Arthur, *The Endoscopic Classification of Representations*, §2.3,
pp. 82–83, (2.3.8)–(2.3.10). Write $\iota(u)=-\overline u$ on
$\mathbb C^n$. For sections $f$ on $P$ and $g$ on $Q$ of the same
unramified family and an invariant positive form $b$ on the inducing
representation, `LeviParabolic.reflectedKernel` is
$$
  \Psi_u(x)=b(f_{\iota(u)}(x),g_u(x)).
$$
The variable $u$ is the parameter for the reverse operator.

## Hypotheses and scope

`HasRadicalExchange.reflectedCompactPair` concerns two members $P,Q$
of the set on which the given family is meromorphic in the compact
picture and realizes the same-Levi integrals. It uses `HasRadicalExchange`
for the two specified quotient measures. The group is Hausdorff,
second countable, locally compact and nonarchimedean with its Borel
structure. The ambient measure is s-finite, left invariant and finite
on compact sets. The inducing representation is smooth with an
invariant positive form. Both parabolics have `HeightData` for the same
subgroup $K$ and height homomorphism. Thus $K$ is compact open,
$G=P.P\,K=Q.P\,K$, and the height is trivial on the Levi projections
of the intersections with $K$.

The conclusion is adjunction in the compact pairing at $s,\iota(s)$
on a nonempty open set of $s$, uniform in the sections. It does not
require the two realization regions to meet after reflection. The
passage to imaginary parameters uses a further continuation step as
in `ReflectedCompactPair.on_imaginary`.

## Proof

For a flat section, the Iwasawa height gives real coefficients $c_P(x)$
such that $f_s(x)=\exp(\langle c_P(x),s\rangle)f_0(x)$, with the
complex bilinear coordinate pairing. Right invariance under the open
subgroup makes the coefficients continuous. Conjugate linearity in
the first argument then gives
$$
  \Psi_u(x)=b(f_0(x),g_0(x))
     \exp(\langle c_Q(x)-c_P(x),u\rangle).
$$
`reflectedKernel.continue_integral` applies
`mul_twistedIntegral_eq_of_isOpen` after any measurable substitution
for $x$ for which the joint integral converges absolutely throughout
both open regions.

Write $A$ for the forward realization region and $W$ for the reverse
one. Use the reverse slice and the restricted ambient measure on $K$.
On $\iota^{-1}(A)$ the two characters have conjugate product one,
so `RadicalExchange.forward_pairing` gives convergence and identifies
the joint integral with the forward compact pairing. On $W$,
`backward_pairing` gives convergence and identifies it with the reverse
pairing. Multiply the latter by the reverse denominator $D$. Its
analytic expression follows by applying the compact linear test
against $f_0$ to the finite expansion of $D(u)J_{P|Q}(u)g_u$.
Flatness makes the tests of the output sections constant.

Continue the resulting identity from $W$ to $\iota^{-1}(A)$.
Since $D$ is analytic on the whole parameter space and nonzero
somewhere, it is nonzero on a nonempty open subset of this last
region. Cancel it there and reflect back. The denominator and regions
were fixed before choosing the sections. Flat extension at the two
parameters therefore proves the result on arbitrary fibres.
