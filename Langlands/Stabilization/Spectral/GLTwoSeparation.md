# The single proper trace for rational $GL_2$

`GLTwoSeparationStatement` specializes Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. II, X.5.1,
pp. 1204–1206, to the identity and the pinned inverse-transpose
involution of $GL_2$ over $\mathbb Q$, with trivial auxiliary characters.
The statement supplies a common choice of measured Borels and the
`ProperInputs` for constructing the operators. In each case it supplies
a `ProperFamily` with one Levi, having the specified rational diagonal
image, and a unique regular pair $i$ represented by the exchange class.
Its `LeviDatum.coefficient` is $1/4$.

For a restricted tensor $f$, put $k=cf$. In the ordinary formula $c=1$
and the measure is the norm-one slice in any given real height coordinate.
In the pinned formula $c=1/2$ and the measure is full Haar. This central
factor scales the test on both spaces. The proper weight $1/4$ comes from
the rational Weyl order and the quotient determinant.

For a set of infinitesimal and away Hecke character pairs, choose any
image label $s$ to define the ambient `ProperFamily.terms`. Their transfer
and return maps satisfy `Realizes` and `Standard`. For every image label
$j$, `GLTwoSelected` gives `DiscreteTermSeparation` with value
$$
 I_j(0,f)=\operatorname{tr}\bigl(\operatorname{pr}_{S_j}R(k)U|_{S_j}\bigr)
                +\tfrac14\operatorname{tr}(X_{j,i}(k)).
$$
Here $S_j$ comes from `levelSelectedParts`, $R$ integrates the canonical
right action, $U$ is the identity or `Pinned.twist`, and $X$ is `fibreOp`
on the selected induced space. Both compressions are trace class. The
second term equals the integral of `mwSum` for every realizing transfer
and standard return family. The tests are integrable in their respective
measures. At each imaginary radius the coefficients on the chosen pairs
are absolutely summable with sum `atRadius` on their image labels.

The geometric and weight assertions combine `GLTwoFamilyStatement` and
`GLTwoCoefficientStatement`. The spectral comparison specializes
`CountedSeparationStatement`. It assumes an archimedean Cartan frame,
`CountedDiscreteSpectrum` for the canonical and induced actions, and a
matching level outside the retained places. Existence of these counts
and exhaustion of any specified expansion by the chosen pairs are
separate questions.
