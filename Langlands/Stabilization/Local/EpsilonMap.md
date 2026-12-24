# The nonarchimedean map of the local geometric defect

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII, introduction, p. 933, and VIII.4.4, pp. 974–978, seek a class whose
orbital integrals give the difference between the endoscopic and ordinary
weighted orbital integrals. `EpsilonMapStatement` gives the construction
from the local and exterior comparisons in the proper Levi case.

## The linear map

`M` is the Levi chart. `B` denotes the ambient compact orbital tests, with
Haar coordinates fixed. `I` and `IE` send Levi distributions to the two
ambient weighted forms. Write $V$ for the chosen strongly regular indices.
`values` restricts the orbital values of an almost compact Levi class to
$V$. `regularDefect` takes $f$ to the function on $V$ given by
\[
 i\longmapsto I_M^{G,\mathcal E}(\delta_i,f)-I_M^G(\delta_i,f).
\]
On `tests00 B q X`, the subspace vanishing locally at the exceptional
ambient parameters `X` of `EpsilonGerm`, `epsilon` applies the linear left
inverse of `values` to that function. A linear left inverse involves a
choice on a complement of the image. Under the hypotheses `values` is
injective and the function belongs to its image, so this choice has no
effect. The definition uses Mathlib's total `LinearMap.leftInverse`, whose
fallback value when injectivity fails has no role in the assertion.

## Hypotheses and conclusion

`GeometricData` supplies the semisimple parameters and heights, the
support inclusion over the equisingular set, local detection by `V`,
finite dimensionality of each local test quotient and the two weighted
germ expansions and comparison inputs of `GermData` at each parameter.
The parameter space is zero-dimensional. `Away` is agreement of the
defect with a prescribed almost compact class $\theta(f)$ off a compact
set depending on $f$. For the comparison from the link formulas this is
$({}^c\theta-{}^c\theta^{\mathcal E})(f)$ with the sign explained in
`WeightedDifference`. The statement takes the exterior comparison as a
hypothesis.

Given the local defect, patching, detection and two evaluation statements,
`Realizes` asserts the defect formula on `V`, uniqueness there, and
\[
 R(\delta)(\epsilon(f))=I_M^{G,\mathcal E}(\delta,f)-I_M^G(\delta,f)
\]
for every geometric $\delta$ and every extension of the height pairing.
It also gives a linear compact correction $c$ with
$\epsilon(f)=\theta(f)+\operatorname{ofCompact}(c(f))$ and a linear lift
to almost compact functions on the group in the chosen twisted chart.
Each lifted function is bi-invariant under some compact open subgroup,
which can depend on $f$. The Schwartz and rational spectral properties
are separate consequences requiring information on $\theta$.
