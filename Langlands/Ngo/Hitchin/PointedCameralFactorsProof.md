# Computing the defect from the local kernels on the pointed space

`pointedCameralFactors` proves `PointedCameralFactorsStatement`. The local
calculation is that of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 3.7.5 and §§3.8.1–3.8.3 (pp. 47–49). The sum and degree formulas
are those of §§4.9.1–4.9.5 (pp. 69–70), here evaluated at the image of a
geometric point of the pointed space.

## The marked component and the comparison map

Rewriting the evaluation of the changed representation gives the comparison
of parameters required by `pointedComponentBaseChange`. This produces a
normalized split component through the projected toral lift and splitting
frame, with the inertia and stabilizer of the given monodromy label. The
toral lift projects into the regular locus. The specialized parameter has a
nonempty regular open, so `AdaptedFrames.nonempty_of_curve` supplies adapted
frames. With these frames, `tameComponentDiscs` gives a smooth affine group
representing the restriction of units from this component. For every choice
of basis and enumerations in the statement, its fixed map $j$ satisfies
`CameralPicardDiscs`.

## One support for the dimensions and conductors

For this $j$, `cameralPicardSupport` supplies arcs $\xi_i$ and formal discs
at all geometric points of the curve. The proof uses the frames on those
same discs to witness `IsSectionArc`. The finite set $T$ outside the regular
open consists exactly of the points where the discriminant order $d_i$ is
positive. At each $i\in T$ the disc kernel $Q_i$ has dimension
$\delta_i = \mathtt{lieDefectDimension}(\xi_i)$.

Write $m$ for `cameralDelta` of the projected parameter. The support formula
gives $m=\sum_{i\in T}\delta_i$. `Finset.sum_coe_sort` rewrites this as a
sum over the subtype indexing the groups $Q_i$. The helper `localDimensions`
casts that sum to `WithBot ℕ∞` and applies `PicardDisc.product_dimension`
using the affineness and smoothness in `IsPicardDiscKernel`. Thus both
$\sum_i\dim Q_i$ and $\dim(\prod_i Q_i)$ equal $m$.

The pointwise identity $2\delta_i+c_i=d_i$ makes the natural number
subtraction in the first conductor formula exact. `lineFrameDegree`
discharges the degree hypothesis for the second formula, taken in the
integers. Together they give

$$
2m=\sum_{i\in T}(d_i-c_i)=\#I\,\deg D-\sum_{i\in T} c_i,
$$

where $I$ indexes all roots. Only the final implication uses
`HasPicardDiscProduct` for $j$. The product conclusion of
`cameralPicardSupport` identifies a smooth representative of the stack
kernel with the product of these very $Q_i$, as in Proposition 4.8.2(3)
(pp. 68–69).
