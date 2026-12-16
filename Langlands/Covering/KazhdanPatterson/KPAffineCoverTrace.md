# Divisibility of affine character multiplicities on a KP cover

`kpAffineCoverTrace` proves `KPAffineCoverTraceStatement`. Let $F$ be a
nonarchimedean local field and $n$ a natural number nonzero in $F$. Take a
central cocycle cover of $\mathrm{GL}_r(F)$, $r=m+1$, with finite abelian
coefficient group of exponent dividing $n$ and the Kazhdan–Patterson
torus law for $H,c$. The pairing $H$ is skew and bimultiplicative with
radical $F^{\times n}$. Give the cover a totally disconnected locally
compact Hausdorff group topology with continuous projection and a Borel
Haar measure $\mu$.

Suppose $S$ is a compact open subgroup mapping onto the Iwahori radical
$I^+$ and consisting precisely of the $n$-th powers of elements above
$I^+$. For a uniformizer, an additive character of the residue field and
a constant tuple of residue weights, let $\varphi$ be the corresponding
affine test pulled back to $S$ and extended by zero. For any admissible
complex representation $\rho$ with faithful scalar coefficient character,
there exists $k\in\mathbb N$ such that
$$
\operatorname{tr}\rho(\varphi)=\mu(S)\frac{n}{d}k,
\qquad d=\gcd(n,r-1+2rc).
$$

## Proof

Let $R$ be the cyclic rotation of `kpAffineRotation` and
$\delta=\det R$. Since $\delta$ is a signed uniformizer, if $\delta^j$
is an $n$-th power then $n$ divides $j$. This follows by writing the
valuation of an $n$-th root as an integral power of the valuation of the
uniformizer and comparing exponents.

The image of $H(\delta,-)$ is cyclic by the faithful complex embedding
of the finite coefficient group. Choose $u$ so that $H(\delta,u)$
generates this image. Its order $j$ divides $n$. By bimultiplicativity,
$\delta^j$ pairs trivially with every element, so the radical hypothesis
and valuation calculation give $n\mid j$. Raising the generator to
$r(2c+1)-1$ therefore gives order $n/d$.

Use a lift of the scalar $u$ and the inverse of a lift of $R$. Their
commutator acts by this root of unity under the faithful coefficient
character, by `commutator_scalar_lift` and skew symmetry. Inverse
conjugation by each element preserves the radical and its constant-weight
test downstairs by centrality and `kpAffineRotation_properties`. The
power description of $S$ carries these properties upstairs. The pullback
satisfies the character test conditions by subgroup multiplication and
projection. Applying `kpCompactCharacterTrace` gives the formula.

This internal argument computes an integral factor in the trace of the
covering test. It allows the multiplicity to be zero.
