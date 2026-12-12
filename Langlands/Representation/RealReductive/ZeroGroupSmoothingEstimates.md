# Bounds for the two-sided smoothing integral

The iterated integral for two-sided convolution samples the input at
`y⁻¹ * g * z`. A bound for the norm of the input on the points sampled by
the two kernel supports gives a bound for the norm of the convolution.
`zeroGroupKernelAbsMass` integrates the absolute value of an ambient
kernel restricted to the norm-one group. The convolution bound uses the
product of the two absolute masses as its constant. The proof applies
the norm inequality and integral monotonicity at each integration.
The compact supports give the needed integrability.

For nonnegative kernels, the same sampled set suffices to compare two
inputs. The comparison allows continuous compactly supported inputs
and constant inputs. On a constant input the average multiplies that
constant by the two kernel masses.
