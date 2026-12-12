# Casimir energy in the full exponential conjugation chart

The right-translated differential pulls back through conjugation by the adjoint action of the conjugating element. This action preserves the invariant form and its inverse pairing. In the chart \((x,Y)\mapsto \exp(x)\,a\exp(Y)\,\exp(-x)\), the derivative in \(Y\) is the restricted exponential derivative followed by conjugation by \(\exp(x)\).

`exponentialChartEnergyLift` conjugates the slice correction parameter by \(\exp(x)\). Its dependence on the chart parameters is smooth near the origin of the fixed Lie algebra. Smoothness of the covector follows by differentiating \(v\mapsto f(\exp(v)b)\) at \(v=0\) in a smooth family of base points \(b\).

The theorem `exists_leftCasimirEnergy_fixedExponentialConjugationSlice` identifies the ambient Casimir energy of two tests with the fixed-parameter energy of their pullbacks plus two conjugation derivatives of the second test. Their generators are the real and imaginary correction parameters of the first test. The equality holds throughout the corresponding product with the orbit parameter space.
