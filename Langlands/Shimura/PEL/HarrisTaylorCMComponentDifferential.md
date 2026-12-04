# The norm-one differential of fixed-level automorphic restriction

The real matrix chart carries the similitude Lie algebra to the Harris real
form. A skew matrix direction has multiplier derivative zero. Its
exponential in the similitude group therefore has multiplier one and
agrees in the chart with the actual norm-one matrix exponential; this is
`cmHarris_pointsExp_normOne`.

On each arithmetic component, restricting a fixed-level automorphic form
and right translating along this exponential gives the same curve as first
right translating the automorphic form and then restricting. Equality of
the derivatives proves equivariance in each real direction. Complex
linearity extends it to the full norm-one Lie algebra
(`cmHarrisAutomorphicSmoothRestriction_lie`). For a real vector in the
kernel of the multiplier differential,
`cmHarrisAutomorphicSmoothRestriction_normOneDirectional` states the
intertwining with the real right derivative along its image under
`normOneRealLieChart`. Together with
compact equivariance, this identifies the actions on the smooth functions
used to compute relative cohomology on the compact quotients.
