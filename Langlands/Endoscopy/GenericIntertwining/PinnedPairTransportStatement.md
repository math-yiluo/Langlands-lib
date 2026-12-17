# Transport of the ordered pair L-polynomial by the pinned twist

AGIKMS, arXiv:2410.13504v3, §2.4, pp. 42–44, use simultaneous conjugation
invariance of the tensor product L-factor. Together with
$\sigma\circ\theta\simeq{}^c\sigma^\vee$, it gives the symmetry of the
ratio $A$ needed for Theorem 1.8.1(2). `PinnedPairTransport` states the
corresponding local input on the representation side over a p-adic
field. It is a proposition, with no proof here.

Let $F$ denote the field of the general linear groups (called $E$ in
the twisted case in the paper). Let $c$ be a continuous algebra
automorphism over a field $K$ with $c^2=1$, including $c=1$. Write
$\theta\tau$ for pullback by `glTwistContinuous` of the appropriate
rank. This uses the signed antidiagonal, inverse transpose and $c$.
For irreducible tempered smooth complex representations $\pi,\sigma$
of positive ranks $n,m$, the assertion is

$$
L(s,\pi\times\sigma^\vee)=1/P(q^{-s})
\quad\Longrightarrow\quad
L(s,\theta\sigma\times(\theta\pi)^\vee)=1/P(q^{-s}).
$$

Both sides use `NormalizedIntertwining.IsBlockPairLPolynomial`, with
the same nontrivial unitary additive character and the same self-dual
Haar measure. The relation refers to the Langlands quotient definition
of the pair polynomial. No invariance of the character under $c$ is
assumed. In particular this formulation requires transport through
the choice of Whittaker character if one works with zeta integrals.

The reversal of the two entries compensates for the duals introduced
by the twist. Applying the implication also to the opposite ordered
pair gives the two transports needed at $s=1$ in the inversion product.
The statement concerns L-factors alone and makes no assertion about
epsilon factors or a choice of Weyl representative.
