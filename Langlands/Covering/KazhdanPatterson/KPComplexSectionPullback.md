# Complex power pullbacks on split slices

At a complex place write $W(y)=|D(y)|$ for the usual complex modulus of
the Weyl discriminant. This is the square root of the normalized complex
absolute value, as in `weyl_linearModel`. Define `kpComplexWeylRatio` by
$W(y^n)/W(y)$, using field division in Lean. Only values with regular
$n$th power enter the orbital identity. At such points the root is regular
by `kpRegular_of_regular_pow`, and `det_ordinaryWeylDifferential` implies
$W(y)\ne 0$.

`kpComplexWeylRatio_match` holds for an arbitrary complex matrix group
function $f$. Pair its extension `coverTest` with the ordinary function
$y\mapsto W(y^n) f(y^n)/W(y)$ in the complex coordinates. This is the
pointwise version of the split translation calculation in
`KPSectionComplexSlice`. The phase is one on the power lift of the split
scalar. Hence `coverIntegral_eq` evaluates the covering side using $f$ on
the powers of the translated orbit. The Weyl ratio is unchanged under
scalar multiplication and conjugation, so the weighted integrands agree
on the same centralizer quotient. The proof uses the two integrals in
`kpTracePlaceMatch` directly and does not assert integrability for arbitrary
$f$.

For a totally complex number field, `kpComplexSectionPullback n g` multiplies
$g(x^n)$ by the product of the local ratios. In rank $r+1$ with $r>0$,
under `KPMezoAssumptionOne`, `KPTraceCoverData.complex_sectionKernelPair`
proves `C.SectionKernelPair hr h1 j g` whenever $g$ is a pure kernel and
$j$ is a smooth compact kernel with this pullback as its underlying function.
Existence of such a $j$ is a separate condition.

To identify the product of the covering factors, `traceInfiniteMap_eq_archProductSection`
uses uniqueness of continuous lifts for the adelic covering map. Both sections
lift the inclusion of the infinite group and agree at the identity. The domain
is connected by `Langlands.Stabilization.Coefficient.connectedSpace_GL`
and the product coordinates. Thus `kpArchTensor_assembly` and
`coverTest_archTestLift` give the desired product for the trace section.
The ordinary product follows by distributing the factors over the product
expression for $g(x^n)$.
