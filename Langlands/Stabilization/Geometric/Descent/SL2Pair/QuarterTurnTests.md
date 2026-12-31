# Descent at the quarter turn from invariant test expansions

This is a specialization of James Arthur, *A stable trace formula II. Global
descent*, (1.4), using the orbital ratios and raw expansions of *A stable trace
formula I. General expansions*, (1.4), (2.4) and (2.6). Over $\mathbb Q$ take

$$
p=\left(\begin{pmatrix}0&1\\-1&0\end{pmatrix},
         \begin{pmatrix}1&1\\0&1\end{pmatrix}\right)
$$

with trivial central data and $S$ containing the real and dyadic places.
Write $\gamma$ for its orbital index and $\alpha$ for the shear index on
the neutral centralizer, the product of the norm-one torus of $\mathbb Q(i)$
and $SL_2$. Write $D_\gamma$ for the ambient basis vector and $R_\alpha$
for the ordinary transport of the shear vector.

## Inputs

`QuarterTurnTests` assumes `RawQuarterTurn` and `RawInvariant.TestAt` for
the two displayed orbits at the split and induced levels. On either side this
requires the invariant elliptic expansion evaluated on admissible tests with
its discrete support and class coverage, support of the elliptic coefficient
family, local variation and the raw measure laws on the indicated rational
class. These hypotheses do not include a coefficient projection identity.
The ordinary germ transport $R$ is given. `RawQuarterTurn` supplies a
pure unipotent representative $y$ meeting the levels in the local class of
the shear, measures $m,n$ with unit orbital ratios $b,d$, and a unit $z$
comparing the orbital integrals on matching tests. It assumes the raw
identity with this same $z$,

$$
f(p,m) = w(c) |\operatorname{Stab}(p)|^{-1} a(y,n)/z,
$$

where $c$ denotes the semisimple part and the stabilizer is in the rational
component group. The central-unit stabilizers in (2.6) are separate from this
component stabilizer. All these orders are one here, as is $w(c)$.

## Calculation

`TrivialQuotient.Isolated.test_other` transports a quotient measure from a
second representative to the isolated one. The orbital ratio transports with
the inverse character. The product of the ratio and raw scalar is independent
of the representative by covariance and inverse scaling. Thus the evaluation
on the isolated class applies to the supplied measure at $y$.

`scale` uses `modelLevels_hyperspecial` and `unipotentClass` to check the
model weight and identify the label of $y$. The discriminant test gives
admissibility of $\gamma$. Isolation on the two groups recovers the elliptic
coefficients $f(p,m)b$ and $a(y,n)d$ from the test expansions. Matching of
measures gives $bD_\gamma=zd R_\alpha$. With $u=b^{-1}zd$ one obtains

$$
D_\gamma=u R_\alpha,\qquad C_{\rm ell}(\gamma)u=A_{\rm ell}(\alpha).
$$

`distribution` gives the resulting equality of weighted linear forms with
the full rational sum. Its other inner terms can be arbitrary by the support
calculation `quarterTurnSum_eq`. When the ordinary transported labels form
the prescribed basis, `normalized` uses the neutral label correspondence
to identify the inverse image of the quarter-turn label with the shear and
to force $u=1$.

For general bases `rescaling` multiplies just the singular vector by $u^{-1}$.
This fixes the regular vectors and gives the same admissible elliptic label.
The coefficient changes inversely. Quasi-splitness on both sides and the
coefficient recursion give the endoscopic sum as well as the invariant sum.
The vector equality alone forces uniqueness by nonvanishing of the basis
vector, even if the coefficient is zero. This is a normalization of one
vector and makes no assertion about matching a full basis in other blocks.
