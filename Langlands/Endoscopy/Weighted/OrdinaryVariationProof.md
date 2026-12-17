# Variation of the ordinary class and its character

`Langlands.Endoscopy.Weighted.ordinaryVariation` proves
[`OrdinaryVariationStatement`](OrdinaryVariation.md). The proof first works
with a compatible group action and an equivariant identification $e$ of
the stabilizer of $x$ with an abelian group $A$. The application takes
$A=T(K)$ for a torus over a nonarchimedean local field $F$ and a separable
closure $K$.

## The base class

The hypotheses $cZ=x$ and $m_\sigma\sigma(Z)=Z$ make $(m,Z)$ a
`DescentPair` in the orbit of $x$. By
[`StableOrbit.descent`](../StableOrbit/DescentProof.md), the transporter
$c^{-1}$ from $x$ to $Z$ gives a locally constant representative
$$
 z_\sigma=c\,m_\sigma\sigma(c^{-1})
$$
of the pair's stabilizer class. The proof of `ordinary_base` maps this
cocycle by $e$ and inverts it in $A$. Pulling back the values by $e^{-1}$
gives the base formula
$$
 u_0(\sigma)=z_\sigma^{-1}=\sigma(c)m_\sigma^{-1}c^{-1}.
$$
For any compatible lift $C$ with $CZ=x$ and
$m_\sigma=C^{-1}\sigma(C)$, descent applied to the **same pair** using
$C^{-1}$ gives a representative $C m_\sigma\sigma(C^{-1})=1$ of the same
class. Thus $\delta_0=(e_*[z])^{-1}=1$, and the character takes the
value one on $d(\delta_0)^{-1}$. The two
transporters can differ.

## Moving to a rational representative

Write $b$ for the transporter from $x$ and assume $cg=b^{-1}$.
`ordinary_move` uses the stabilizer cocycle $t_\sigma=b^{-1}\sigma(b)$,
locally constant by the hypothesis on the orbit maps in $B$. It multiplies
$e(t_\sigma)$ by the base representative in $A$, using the pointwise
[cocycle product](../LocalDuality/AbelianH1.md). In $B$ the values pull back to
$$
 t_\sigma u_0(\sigma)
 = c g\,\sigma(g)^{-1}\sigma(c)^{-1}\sigma(c)m_\sigma^{-1}c^{-1}
 = c\bigl(g\,\sigma(g)^{-1}m_\sigma^{-1}\bigr)c^{-1}.
$$
This is precisely the representative in `HasOrdinaryClass`. For fixed
$c,g,m,e$, that formula determines each value by injectivity of $e^{-1}$
and of the stabilizer inclusion. Hence `ordinary_unique` gives uniqueness
for both labels. Cancelling the base class now gives
$\delta\delta_0^{-1}=e_*[t]$.
[`StableOrbit.parametrization`](../StableOrbit/ParametrizationProof.md)
identifies $[t]$ as a function of the rational class, so the transporter
weight also depends only on that class.

## Inverting the parameter

In any fixed class coordinates $d$, write $s_\kappa$ for restriction of
the fixed dual point $\kappa$ to the torsion coinvariants. Since restriction
is a homomorphism into the group of characters, `inverse_evaluation` gives
$$
 \frac{s_\kappa(d(\delta)^{-1})}{s_\kappa(d(\delta_0)^{-1})}
 = s_{\kappa^{-1}}\bigl(d(\delta\delta_0^{-1})\bigr).
$$
Substitution of $e_*[t]$ and passage from complex units to complex numbers
give the positive `transporterWeight` at $\kappa^{-1}$.

[`LocalDuality.torusDuality`](../LocalDuality/TorusDualityProof.md)
supplies existence and uniqueness of the cup-normalized class map.
When $d$ has this normalization, `IsTorusClassMap` evaluated at
$\kappa^{-1}$ is exactly the value criterion for `IsKappaCharacter` in
the identity chart, with $\kappa^{-1}$ itself as witness. The calculation
assumes a compatible lift only for the base normalization and requires no
comparison of $d$ with a valuation map.
