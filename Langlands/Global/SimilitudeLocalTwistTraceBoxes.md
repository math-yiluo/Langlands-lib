# Matching finite-place trace boxes under hermitian twisting

The central and special unitary trace chart images are the exponential images of the two subspace balls in a finite-place similitude Lie algebra. The split trace chart image uses their sum. `IsLocalNormMultiplierTraceBox` records factor-one trace normalization, the kernel criterion, the open product decomposition, injectivity on the central factor, and the product formula for the mass of the split box. `IsIsometricLocalNormMultiplierTraceBox` also records preservation of distances in the ambient norm.

The central trace box is compact because the central Lie subspace is closed and the chart is continuous on a compact ball. The two central chart membership lemmas express this box by the underlying exponentials of central Lie vectors in the ball.

`exists_isometricLocalTwistTraceBoxes` applies the same left regular norm to the original and twisted Lie algebras. A common radius meets the bounds for both trace charts, both local kernel criteria, and `smallExponentialSubalgebra`. Applying that result to the full ambient algebra makes `exp x - 1` isometric on the ambient ball. Translation by one and restriction to each Lie ball give the distance formulas for the two exponential charts.

The two central Lie subspaces coincide. Each vector in their common ball lifts into both charts by the central summand of `similitudeLieSumEquiv`. The resulting group points have the same underlying exponential, which commutes with the twisting element. The norm-multiplier values agree by `rationalNormMultiplierMap_eq_twist_of_commute`, giving equality of the central images in the common torus. The equality of the central Lie subspaces gives equality of their additive trace volumes.

Forgetting the distance law gives `exists_localTwistTraceBoxes`.
