# Recovering the ordinary Lie factor from the group factor

`LieNormalizationStatement` concerns a characteristic-zero nonarchimedean
local field $F$, a normed ultrametric algebraic closure $K$ with continuous
structure map, and an ordinary context on connected reductive $G,S,H$.
The context must carry the specified roots. Assume the existence of a
relative Lie value on each pair of diagrams and the toral auxiliary data
`B.AuxiliaryOn` on every diagram. Fix a group factor $\Delta$ satisfying
`B.Absolute`.

The two other inputs are `Tempered.ExponentialRelativeFactorStatement`
and `Tempered.ImageDescentStatement`. The conclusion includes independence
of the relative Lie value from diagrams and choices, in the sense of
`RelativeWellDefined`. There is a **unique** `OrdinaryData` $D$ with all
three properties below.

* `OrdinaryGeometry` identifies the rows with the ambient regular locus
  `C.Rows`, the image relation with existence of a diagram, and the ratios
  of the nonzero coefficients with the relative Lie values.
* `Tempered.KernelRows.Homogeneous` gives stability of the rows and
  invariance of the Lie coefficients under simultaneous square dilation
  on those rows.
* `AlongSquares` fixes the scalar. For each image pair $(y,x)$ and every
  sufficiently small nonzero $t\in F$, exponentials $h$ of $t^2 y$ and $g$
  of $t^2 x$ exist. For every such pair of exponentials,
  $$
  \Delta(h,g)=D.\Delta(y,x)\,
    \frac{d_G(t^2 x)}{d_H(t^2 y)},
  $$
  where $d$ is `lieDiscriminantFactor`. The bound on $t$ may depend on
  $(y,x)$.

This is an internal normalization step for ordinary group transfer. Its
origin is the combination of independent square dilation of relative Lie
values (`Tempered.RelativeDilationStatement`) with comparison of two small
exponential pairs. These relations allow a separate small dilation for
each pair. The support condition in `OrdinaryData` prescribes zero on
nonimages, so the formulation also covers an empty image relation.
