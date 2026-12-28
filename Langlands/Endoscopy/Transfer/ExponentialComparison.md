# Ordinary group and Lie comparison on exponential charts

`Langlands.Endoscopy.Transfer.Exponential.ExponentialComparisonStatement`
connects three reductions for a nonarchimedean local field of characteristic
zero. These are the [ordinary Lie transfer implication](../LieTrace/OrdinaryImplication.md),
[transfer near the identity](ExponentialTransfer.md) and
[semisimple descent](SemisimpleDescent.md). The new comparison concerns
the change from normalized orbital integrals to raw orbital integrals.

## Discriminants

Assume the [stable discriminant theorem](../Tempered/StableDiscriminantStatement.md)
`Tempered.StableDiscriminantStatement`. For an ordinary connected reductive
group and a pair $(X,g)$ in the convergent matrix exponential graph, the
complex-valued group square root `sqrtDiscriminant` equals the real Lie
square root `lieDiscriminantFactor` viewed in $\mathbb C$. The differential
of the ordinary inner automorphism is the adjoint action used in the
stable discriminant theorem. Both determinants use the quotient by the
kernel and the residue-normalized absolute value.

Let $C$ be an exponential `Neighborhood` with Lie data $D$.
For a row $p$ let $Y_p$ be the logarithm of its **projection** to the
endoscopic group, and write $X_{pi}$ for its $i$-th matching Lie point.
The group fourth term at this entry is

$$
d_{pi}=\frac{|D_{\mathfrak g}(X_{pi})|^{1/2}}
                 {|D_{\mathfrak h}(Y_p)|^{1/2}}.
$$

In particular this denominator uses the endoscopic group downstairs,
even when the auxiliary extension is nontrivial.

## Relative factors

Write $a_{pi}$ for `groupTerm`, the extended group factor before the
twist multiplier and the fourth term, and $b_{pi}$ for `lieTerm`, the
coefficient $D.\Delta(Y_p,X_{pi})$. The raw coefficients in
[`Neighborhood.Relative`](ExponentialTransfer.md) are respectively
$t a_{pi}d_{pi}$ and $b_{pi}d_{pi}$, where $t$ is `NormData.twistRoot`.
The relative equation for the raw coefficients is equivalent to
`NormalizedRelative`, namely

$$
a_{pi}b_{qj}=a_{qj}b_{pi}
$$

for all rows and entries. The comparison cancels the same nonzero
$t d_{pi}d_{qj}$ on both sides. It also covers the case with no pairs.

## Application to transfer

Assume additionally `LieTrace.OrdinaryImplicationStatement`. An
`OrdinaryChart` supplies ordinary Lie endoscopic geometry, compatible
kernel measures, the relative Fourier kernel comparison, the two group
charts, auxiliary lift, a neighborhood with its transversal and measure
identifications, and the normalized relative equation above. Then every
source test admits matching near the identity in the sense of
`Descent.AtIdentity`.

For the global conclusion let the descent parameters have zero-dimensional
target. Suppose that near each parameter either the matching loci are
empty or there is a semisimple chart with the relative factor comparison,
source restriction and stable lifting, and an `OrdinaryChart` on every
lower branch. Then every source test admits a single matching auxiliary
test on all rows. Ordinariness is imposed on the lower exponential charts.
The conclusion is conditional on the indicated geometry and comparisons,
including the kernels. Constructing them for a particular datum remains a
separate problem. No fundamental lemma enters directly.
