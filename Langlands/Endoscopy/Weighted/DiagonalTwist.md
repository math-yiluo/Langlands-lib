# Matching the cyclic deck action to a local quotient

Let $F$ be a nonarchimedean local field of characteristic $p>0$, and let
$\pi$ be a finite unramified quotient onto $\Gamma$. Given a positive multiple
$n$ of $|\Gamma|$ prime to $p$, `DiagonalTwist.exists_twist` gives the following
data over the residue field $k$ and a finite residue extension $K/k$ of degree
at least three.

* A diagonal pencil of exponent $n$ and an unramified power-series expansion
  over $K$ for $\pi$.
* A homomorphism $d:\mu_n(K)\to\Gamma$ sending the multiplier on the twisted
  fibre to the image of the Frobenius lift of the expansion.

The other marked multiplier maps to the identity. The homomorphism is onto
because every element of the quotient is a power of the image of that lift.

Choose a covering unramified stage of degree divisible by $3n\varphi(n)$ and
apply `Covers.exists_series`. The cardinality formula for residue fields shows
that $[K:k]$ is this stage degree. Euler's theorem gives $n\mid |K|-1$, so
`DiagonalPencil.nonempty` applies. Write each deck element as a power of the
primitive multiplier $\xi$. Send $\xi^i$ to $g^i$ for the given Frobenius
image $g$. Equality of two powers of $\xi$ gives congruence of their exponents
modulo $n$. Since $g^n=1$, the image is independent of the chosen exponent,
which also proves multiplicativity.

Under the prime-to-$p$ hypothesis on $|\Gamma|$, `degree_choice` gives the
explicit choice $n=(p+1)|\Gamma|$. This guarantees $n>1$ even for the trivial
quotient. The construction uses no lower bound on $|k|$. Size bounds for
regular values enter separately in the interpolation argument.
