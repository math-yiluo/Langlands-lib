# Proof of cancellation for opposite weights

`pairedRatio` proves `PairedRatioStatement`, which formalizes
Mœglin–Waldspurger X.4.1: equation (1) on p. 1178 and the lemma proved on
pp. 1178–1179. The theorem has two parts. The first is the derivative
formula for `pairedVariation f g c z` for every increment factor $c$. The
second assumes the conjugation relation on the Euler polynomials and gives
the holomorphic continuation of the symmetric expression (1) through each
point of the imaginary axis. The proof uses `HasPartialL.unique` from
`AdjointLFactorProof`, and `HasPartialL.nonzeroMeromorphic` and
`weightRatio_nonzero` from `SpectralShiftProof`.

## Derivative for every increment

Let $f$ be differentiable and nonzero at $z$. The quotient rule gives
$c f'(z)/(2 f(z))$ as the derivative at zero of $f(z+cs)/f(z+cs/2)$
(`half_shift`). Both quotients in `pairedVariation` equal one at $s=0$,
so the product rule adds their derivatives (`variation_deriv`). This holds
for every $c$ in the second quotient. The case $c=1$ is the symmetric
expression (1). The case $c=-1$ is the literal common shift of the weight
parameter, which gives the two scalar coordinates opposite increments.
Only $c=1$ is used for the continuation below.

## Reflection

Write $h^*(s)=\overline{h(\bar s)}$. Conjugating both the argument and the
value preserves complex differentiability, so reflection preserves
analyticity (`analytic_reflected`). Reflecting a local pole-clearing factor
shows that reflection also preserves meromorphy (`mero_reflected`). The
residue cardinalities are natural numbers, so conjugation commutes with
their complex powers once the exponent is conjugated (`eval_conj`).
Conjugating the Euler product of $L$ term by term gives the Euler product
for $L^*$ with the coefficientwise conjugate polynomials, on the same
half-planes (`reflected_L`). Suppose $q_i=\overline{p_i}$. Uniqueness of
`HasPartialL` then gives $M=L^*$ on punctured neighborhoods. Translating by
one gives $g=f^*$ on punctured neighborhoods, where $f$ and $g$ are the two
normalizing ratios (`reflected_ratio`). This is the first conclusion of the
second part.

## Equal orders and cancellation

The orders of $f$ and $g$ are finite (`HasPartialL.nonzeroMeromorphic`,
`weightRatio_nonzero`). Near $\bar w$, write $f$ as an integral power of
$s-\bar w$ times a function that is analytic and nonzero at $\bar w$.
Reflecting this factorization shows that the order of $f$ at $\bar w$ equals
the order of $g$ at $w$ (`order_conj`). On the imaginary axis
$\overline{-z}=z$, which gives the equality of orders in the statement.

Composition with negation preserves order. Hence the quotient $f/G$ with
$G(w)=g(-w)$ has order zero at $z$. So it agrees on a punctured
neighborhood of $z$ with a function $u$ that is analytic and nonzero at $z$
(`cancel_pair`). The function $H=u'/(2u)$ is analytic at $z$. Shrink the
punctured neighborhood until $f$ and $G$ are differentiable and nonzero at
each of its points. There the logarithmic derivative of $f/G$ equals that of
$u$. It is also twice the symmetric expression, since
$G'(w)/G(w)=-g'(-w)/g(-w)$. Hence `pairedLogDeriv f g` agrees with $H$ on
that punctured neighborhood. At each point $w$ of it, the derivative formula
with $c=1$ identifies $H(w)$ with the derivative at zero of
`pairedVariation f g 1 w`.
