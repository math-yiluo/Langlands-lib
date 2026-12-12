# Cancellation of logarithmic periods on a monodromy block

In Appendix A.1 of *Asymptotic behavior of matrix coefficients of
admissible representations*, Duke Mathematical Journal 49 (1982),
869–930, Casselman and Miličić form a periodic amplitude by cancelling
the action of the basic deck transformations. This module gives the
cancellation identity for an evaluation map into continuous linear
operators on a simultaneous monodromy block.

The complex parameter in coordinate \(i\) is \(w_i/(2\pi\mathrm{i})\).
`logarithmicMonodromyAmplitude` precomposes evaluation with
`monodromyTuplePower` at the negative of that parameter. Under a basic
period the parameter increases by the corresponding standard basis
vector. In Lean the tuple addition law cancels this vector against the
block power at one from the translated evaluation. The periods that
fix the amplitude form an additive subgroup of the integral lattice.
The standard basis vectors generate this lattice, so the amplitude is
invariant under all periods.

Composition with the tuple power at the positive parameter recovers
evaluation by the inverse identity. The amplitude is differentiable on
the logarithmic domain whenever evaluation is differentiable there.

For joint holomorphic evaluation with fixed basic period operators,
`exists_logarithmicParameterMonodromyAmplitude` cancels the periods at
each parameter and uses `logarithmicParameterDescent`. Its amplitude
is holomorphic in the parameters and the active exponential coordinates
together.
