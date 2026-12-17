# The twisted weighted integral of the unit

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§2.2–4,
pp. 122–124, defines a weight using a family on a real space, then an
orbital integral on a left quotient. `twistedUnitIntegral` gives the
integral with the square root of the absolute discriminant. For the
individual $r$ of §2.4 one still divides by the component index, as in
[the transfer sum](RegularSupport.md).

## Logarithmic heights and weights

Use the notation of [Arthur families](../../LinearAlgebra/GMFamilies.md).
Use for $E$ the relative space before restricting to the Levi, with the
chosen invariant inner product, for $R$ the relative roots as vectors and
for $a$ the Levi space $\mathfrak a_{\widetilde M}$. These inputs must
realize the chambers for the twisted parabolics and their simple relative
coroot rays. The denominator `theta` uses the simple root vectors, with
Gram volume for their lattice covolume. Positive rescaling along the rays
cancels between this volume and the product of the evaluations. In §2.2
the coroot is a sum of coroots over one restriction. Their orthogonal
projections are positive multiples of the vector of that restriction
for a Weyl invariant inner product.

In the Iwasawa decomposition $x=u m k$ for $P$, use the height $H_P(x)$
with $\langle\chi,H_P(x)\rangle=\log|\chi(m)|_F$ on invariant characters.
`heightFamily` gives $\exp(-i\Lambda(H_P(x)))$. `weightRegular` excludes
the zeros of all the denominators. `twistedWeight` is the limit at zero
along this set of
$$
 \sum_{P} \exp(-i\Lambda(H_P(x)))\,\theta_P(i\Lambda)^{-1}.
$$
When the family sum has a continuous extension and the regular set is
dense this is its value at zero. A raw family sum evaluated at zero in
Lean would divide by zero in positive relative dimension.

## Points, measures and integration

Let $B$ be the [twisted space](../TwistedSpace.md) of points. `TwistedUnit`
records a compact open subgroup $K$ and a point $b$ with $Kb=bK$.
`TwistedUnit.test` is the characteristic function of this set. Take an
element $\delta$, and $H$ the rational points of the identity component
of its algebraic centralizer. `UnitQuotientMeasures` asks for a closed
subgroup, Haar measures with ambient mass one on $K$, right invariance
of the supplied subgroup measure through an instance, and a
[compatible measure](../../Analysis/Local/QuotientMeasure.md) $d\nu$ on
$H\backslash G$. Compatibility includes the Weil integration formula.
Torus measure transport is a further condition on the choice of $dh$.

For the action $\sigma$ of $\delta$ on the Lie algebra, `twistedDiscriminant`
computes $D=\det(1-\sigma\mid L/\ker(1-\sigma))$. The factor uses the
[residue normalization](../../LocalField/ResidueNormalization.md)
$|\varpi|_F=q^{-1}$. `twistedIntegrand` descends by the stabilizer
condition, triviality of $\omega$ on $H$ and left invariance of the weight.
The resulting integral is
$$
 |D|_F^{1/2}\int_{H\backslash G}
  \mathbf 1_{K b}(x^{-1}\delta x)\,\omega(x)\,v_{\widetilde M}(x)\,d\nu(x).
$$

These definitions separate evaluation from the hypotheses for the group
application. The inputs still require a hyperspecial model, a realization
of the root and height data, the differential action, the correct
connected subgroup, the character and normalized measures. The evaluation
function itself accepts supplied heights and quotient measure. It requires
the stated invariance to form the quotient. It does not establish the
family conditions, convergence of the limit or integrability. Lean's
`limUnder` and Bochner integral are total operations.
