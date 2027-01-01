# The stable pair from the full descent action

`descentWeyl` proves [DescentWeylStatement](DescentWeyl.md). It extracts the
Weyl factor of the common action in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.6.4, p. 840 (1) and p. 843 (5).
In these coordinates the based factor includes the entire action
$\omega_{G'}(\sigma)\sigma_{G^*}$. The result gives a
[stable pair](StableParameters.md) as in VII.1.1, p. 749 (1), before imposing
the positive-system condition (2) or passing to conjugacy classes.

## Extracting the cocycle

Write $B$ for the [based projection](../../GroupScheme/Reductive/BasedRootDatumProjection.md)
of the supplied pinning and put $b_\sigma=B(\delta(\sigma))$. Inverting the
Weyl element $B(g)g^{-1}$ from `basedRootDatumProjection_correction` shows
that $gB(g)^{-1}$ is Weyl. Use the identification `A.ι` to define $\omega$ by

$$
w_\sigma=\iota(\omega(\sigma))=\delta(\sigma)b_\sigma^{-1}.
$$

This gives $w_\sigma b_\sigma=\delta(\sigma)$. The map $\omega$ is locally
constant because it is the composite of the locally constant $\delta$ with
a fixed function. Multiplicativity of $\delta$ and $B$ gives

$$
w_{\sigma\tau}
=\delta(\sigma)\delta(\tau)b_\tau^{-1}b_\sigma^{-1}
=w_\sigma\bigl(b_\sigma w_\tau b_\sigma^{-1}\bigr).
$$

By `A.gal` the parenthesized term is the image of the Galois translate of
$\omega(\tau)$. Injectivity of $\iota$ gives the cocycle law. Substituting
$w_\sigma b_\sigma$ into the given fixed-point equation for $\mu$ and using
`A.weyl` and `A.based` yields
$\operatorname{act}(\omega(\sigma))(\operatorname{base}(\sigma)(\mu))=\mu$.
These are exactly the data of `StableParameters.Pair` with coordinate $\mu$.

## Triviality and uniqueness

If $\omega(\sigma)=1$, the factorization gives $\delta(\sigma)=b_\sigma$,
which is based. Conversely, `basedRootDatumProjection_of_based` fixes every
based automorphism, so the defining formula gives $w_\sigma=1$ in this case.

For any other factorization $\iota(\omega'(\sigma))b'(\sigma)=\delta(\sigma)$
with $b'(\sigma)$ based, apply $B$. Its kernel is the Weyl group by
`basedRootDatumProjection_eq_one_iff`, and it fixes $b'(\sigma)$. Thus
$b'(\sigma)=b_\sigma$. Right cancellation and injectivity of $\iota$ give
$\omega'(\sigma)=\omega(\sigma)$. This works pointwise for arbitrary
competing functions, so function extensionality gives both equalities.
