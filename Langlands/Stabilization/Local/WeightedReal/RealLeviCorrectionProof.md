# Evaluating the products on Levi root systems

`realLeviCorrection` proves `RealLeviCorrectionStatement`. It establishes
the spectral values used in the real perturbation formulas of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2(2) and II.1.5(1), and the smooth variation of the Levi
coefficient of the comparison family after cancellation.

## Gluing at the spectral walls

The proof tests that a vector lies on a given root line by testing
membership in every subspace containing that root. The leading term has
this property by the coroot hypothesis. Subtracting the recursively
computed vectors on higher multiples preserves it, by induction on the
recursion depth. For projection, pull the test subspace back along the
linear map. Every root contributing to the fiber then belongs to the
pullback. The same argument works for the final coordinate isometry,
and the sum over positive multiples in Arthur's prescription stays on
the given line.

The products are smooth in the spectral parameter by the exponential
formula. At a common wall of adjacent chambers, an ambient root present
on just one side restricts to a multiple of the wall normal. Taking the
test subspace to be the kernel of the spectral parameter shows that
the corresponding factor is one. The remaining factors agree.

## Cancellation inside each Levi

Write the Levi flat \(L\) as `leviSpaceOf R q` for \(q\in a\).
Its roots are precisely the ambient roots orthogonal to \(q\). This
identifies them with `leviRoots` of the face determined by \(q\) and
gives both the root set and Levi flat conditions for the spectral
extension theorem `smooth_cM_zero`. That theorem also shows that the
approach filter through `weightRegular U a` is nontrivial. Applied to a
constant family of parameters, it gives the claimed spectral convergence.

For a chamber determined by \(x\in a\) in the Levi, the restricted
positive roots are the restricted ambient roots positive at \(x\)
that are also orthogonal to \(q\). Both tests are constant on each
block of positive multiples. Thus `cancel_multiple_factors` applies
to each retained block by `realCorrectionComparison`. This proves
equality of the two comparison coefficients on regular heights.
Finally apply `smooth_cM_zero` to the jointly smooth residual product
and restrict the resulting continuity at zero to regular heights.
