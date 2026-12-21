# Split odd special orthogonal groups in all ranks

Let $K$ be a field of characteristic zero and $l$ a finite index set.
`isConnectedReductive_charZero` establishes connected reductivity of the
full norm-one group of the scalar quadratic form
$z^2+\sum_{i\in l}x_i y_i$. The proof also covers the one-dimensional
and three-dimensional quadratic spaces. `isMaximalTorus_diagonalTorus_charZero`
gives maximality of the diagonal torus in this group.

## The short root calculation

For either signed hyperbolic index $a$, write $\bar a$ for its partner,
$0$ for the axis index and $D_a$ for `shortMatrix a 1` minus the identity.
The action on **columns** of the standard representation gives

$$
 D_av=-2v_a e_0+(v_0-v_a)e_{\bar a},\qquad
 D_a^2v=-2v_a e_{\bar a}.
$$

A nonzero subspace stable under all these matrices contains a vector $w$
with nonzero axis coordinate. Indeed, if a nonzero vector $v$ in the subspace
has $v_0=0$, choose $a$ with $v_a\ne0$ and take $w=D_av$.
Now $D_aw$ when $w_a=0$, and $D_a^2w$ otherwise, is a nonzero multiple
of $e_{\bar a}$. This proves `single_mem_of_short_stable` for each
hyperbolic basis vector. When $l$ is empty its conclusion is vacuous.

A smooth connected normal unipotent subgroup has a nonzero subspace of
fixed vectors. Normality on all test schemes gives stability under the short
matrices by `mulVec_mem_fixedSubmodule`. Thus it fixes all hyperbolic basis
vectors. `hom_eq_one_of_even_fixed` then makes its inclusion trivial. This
last result uses the determinant-one condition, including in dimension one.
The argument proves `hasTrivialUnipotentRadical_charZero` over $K$ itself.
Applying it over the algebraic closure and transporting along
`baseChangeModelIso` gives geometric triviality.

## Connectedness and the torus

The polar matrix is invertible by `polarKernel_eq_bot`. Reindexing the
coordinates by a finite ordinal preserves invertibility. The resulting
form has positive dimension, so `CliffordSpin.connectedSpace_scalarNormOne`
applies. `Quaternionic.ScalarNormOnePoints.reindexGroupIso` transports
connectedness back. Together with smoothness and affineness of the odd
model this gives connected reductivity. Finally `finrank_weightSpace_zero`
identifies the dimension of the diagonal torus's zero weight space with
its Lie dimension, as required by `isMaximalTorus_of_finrank_zeroWeight`.

These are internal deductions from the scalar-form, short-root and
Lie-algebra calculations in the Library. The short-root argument uses
only division by nonzero field elements, with no restriction on residue
characteristic.
