# Mixed words on the ordinary inducing lines

`sectionWord` acts on scalar functions on adelic $\mathrm{GL}_2$ by the
outside convolutions from `ordinaryTest`. The list gives the operator order,
so the rightmost test acts first. The Haar measure at each place gives the
spherical subgroup mass one.

For a finite set $V$ and a matrix $M$ of size $n$, put
$$
 D(l)=\operatorname{tr}\bigl(M\,(L_j(\operatorname{sectionWord}(l) B_k))_{j,k}\bigr).
$$
This is `scatteringWord`. The $B_k$ are scalar functions, and the $L_j$
are complex linear functionals on the space of such functions. The intended
use takes test images as columns and reads their coordinates by the $L_j$.
The weight $M$ can include a logarithmic derivative of an intertwining
operator, the measure constant and a sign. The definition permits any weight
independent of the word.

This is an internal calculation for the continuous contribution in
`KPRankTwoOperatorComparison`. It uses the spherical section model of
`KPRankTwoBorelSection` and the absolutely summable lines of
`KPRankTwoLineTrace`.

## Extracting the word

Suppose that each column satisfies `IsOrdinarySectionAt` at all outside
places with the same parameters $z_w$. Then `sectionWord_eq` gives scalar
action by `word l z`. The proof inducts on the list and uses
`IsOrdinarySectionAt.integral` for each convolution. `eval_ordinaryTest`
evaluates the normalized first generator and the integral power of the last
unit, giving $(z_0+z_1)^m(z_0z_1)^k$ even for $k<0$. Repetitions of a place
are allowed. Linearity of each coordinate, left matrix multiplication and
trace yields `scatteringWord_eq`, namely $D(l)=\operatorname{word}(l,z)D([])$.

## Varying the spectral parameter

Allow the size to depend on a line index $i$, and all the matrix data to
depend on $i$ and $s\in\mathbb R$. Given unit-modulus uniformizer values
$a,b$ on that line at an outside place of residue cardinality $q$,
`inducingTwist` takes $(a q^{-is}, b q^{is})$. This corresponds to the
opposite norm powers $|\cdot|^{is}$ and $|\cdot|^{-is}$. The frequency
$-\log q$ is nonzero. `UnitaryLine.of_twists` puts this pair in the form
required for `LineTrace`.

Assume the spherical conditions on the columns at these twisted parameters.
`lineTrace_of_scatteringWord` proves `LineTrace` for
$$
 l\longmapsto\sum_i\int_{\mathbb R} D_{i,s}(l)\,ds
$$
if $D_{i,s}([])$ is integrable on each line and the integral norms are
summable over $i$. Use the empty-word traces themselves as densities. The
norm of the word is bounded by $2^{\sum m}$ because the two parameters have
modulus one. Thus the series of integrals converges absolutely for every
word. `lineTrace_of_scatteringWord_decay` derives the analytic hypotheses
from almost everywhere strong measurability and a bound
$c_i(1+|s|)^{-2}$ almost everywhere with $\sum_i c_i$ summable.

These results are conditional on the specified section and density data.
They do not construct the automorphic scattering matrix or establish its
decay. A separate point term at a self-associate parameter is outside this
Lebesgue integral calculation.
