# Evaluation on a finite global band

`Theta.DivisorLift.evaluate` constructs a homomorphism from `LevelPoints` to
a finite abelian group $A$. It uses a [regular presentation](ThetaResolution.md)
with character projection $c:X\to A^*$ and a [divisor lift](ThetaDivisor.md)
$P$ of $N d$. This is an internal realization of the passage from functions
on chosen lifts to equivariant maps into the character module in Kaletha,
*Global rigid inner forms and multiplicities of discrete automorphic
representations*, §3.3, Lemma 3.3.2(1), pp. 26–27. We take the negative of the
weight so that evaluation on the [identity cycle](IdentityPairing.md) gives
an inverse product.

## The character

With the notation of the divisor lift, define $H:X\to M$ by
$$
 H(x)(v,q)=-P(q^{-1}x)_v/N\pmod{\mathbb Z}
$$
for $v\in S$, and zero elsewhere. The map `frac` sends an integer $k$ to
$k/N$ in $\mathbb Q/\mathbb Z$ and has kernel $N\mathbb Z$. All entries
are killed by $N$, and each column sums to zero by the degree of $P$.
For $v\in S$, the pairs $(r,u)$ with $r\dot u=q\dot v$ are exactly
$(q\iota_v(\tau),v)$ for $\tau$ in the local quotient. The first coordinate
of the place forces $u=v$, and the stabilizer of $\dot v$ is the image of
the injective inclusion $\iota_v$. Thus `sum_coset` evaluates the sum of
weights in that coset as $N d(x)_{q\dot v}$ by `norm_at`. Its image under
`frac` is zero. These are precisely the conditions in [characters](Characters.md).
The formula is additive and equivariant for the quotient action, and it
vanishes on all permutation generators $\beta_{qj}$ by their translation
law and divisibility of $P$.

## Descent and evaluation

For a geometric point $p$ of the finite band, $x\mapsto p(H(x))$ is a
multiplicative functional trivial on those generators. By `Presentation.descends`
it determines $a=\operatorname{evaluate}(p)$ with
$c(x)(a)=p(H(x))$. Separation by the $c(x)$ proves multiplicativity and,
when $c(\sigma x)(\sigma a)=\sigma(c(x)(a))$, Galois equivariance.

The computation `char_identityMap` gives, for a root ratio $z$ and reference
place $b$,
$$
 c(x)\bigl(\operatorname{evaluate}(\operatorname{identityMap}(b,q,z))\bigr)
 =\left(\prod_{v\in S} z(q\dot v,b)^{P(q^{-1}x)_v}\right)^{-1}.
$$
Indeed the numerator selected by `Numerator.num` for each fraction differs
from the signed weight by a multiple of $N$. Since the ratios are $N$-th
roots of unity, `pow_num_frac` replaces the natural exponents by these signed
integer exponents.
