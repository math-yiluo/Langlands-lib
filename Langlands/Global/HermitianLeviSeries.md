# Rational changes of frame in the two adelic series

For a rational unit $t$, `frameLeviFrequency` permutes the invertible
symmetric frequencies by $u\mapsto tu\sigma(t)$. The inverse is the
same construction with $t^{-1}$. In `adelicFramePhase_levi`, replacing
$x$ by $xt$ in the quadratic phase is equivalent to replacing $u$ by
$tu\sigma(t)$. Indeed the Hermitian value becomes
$\sigma(t)\langle x,x\rangle t$, and cyclicity of regular trace moves
the last factor to the front at both the real and finite components.
`phaseIntegralSeries_levi` follows by reindexing and the change of
variables `integral_adelicFrameRight`, including at zero frequency.

`integral_puncturedThetaMeasure_levi` gives the corresponding integral
identity for a punctured theta measure from a finite parameter measure
and a family of transformations commuting with right multiplication by
$t$, measurable on each rational vector. It follows directly from
`puncturedThetaMeasure_apply` by restricting the lattice permutation
`adelicFrameRight_permutes` to nonzero points. For a unit distinguished
level, `adelicUnitaryAction_levi` supplies commutation for the adelic
isometry group by applying `frameUnitary_right` to both inverses.
