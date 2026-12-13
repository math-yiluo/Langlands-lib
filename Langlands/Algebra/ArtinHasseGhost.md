# The Artin–Hasse exponential and its logarithmic derivative

For a prime $p$, `Langlands.ArtinHasse.series p` is the formal power series

$$
 E_p(X)=\prod_{d\ge 1,\ p\nmid d}(1-X^d)^{-\mu(d)/d}
 \quad\text{in }\mathbb Z_p[[X]].
$$

This is the Euler product of Fontaine, *Groupes p-divisibles sur les corps
locaux*, Astérisque 47–48 (1977), Chapter II, no. 6.1, printed pp. 108–109,
with the $p$-local integers mapped to the $p$-adic integers. The sign here
normalizes the linear term to $+X$. Working over the $p$-adic integers
allows the use of the binomial ring structure to form each factor.

For $f$ with constant coefficient one, `ghost f` is $Xf'/f$. It converts
products to sums and commutes with coefficient maps and rescaling.
Substitution of $X^d$ multiplies the substituted logarithmic derivative
by $d$. In a characteristic-zero domain the ghost coefficients through
degree $n$ determine the series through that degree. The proof compares
coefficients of $(Xf'/f)f=Xf'$ by induction, cancelling the nonzero
integer $n$ in each positive degree. Conversely, `ghost_congr` follows
by comparing products through degree $n$ and multiplying by an inverse.

The binomial coefficient recurrence obtained from the descending
Pochhammer polynomial gives the differential equation for $(1-X)^a$.
Consequently, in positive degree $n$, the factor indexed by $d$ contributes
$\mu(d)$ if $d\mid n$ and $p\nmid d$, and zero otherwise. For any cutoff
at least $n$ the sum is the divisor sum of the Möbius function on the
prime-to-$p$ part of $n$. Möbius inversion makes this one exactly when
$n$ is a power of $p$. This calculation proves stabilization of the finite
products and `series_ghost` for their coefficientwise limit. In particular
`series_constant` and `series_linear` give the first two coefficients.
