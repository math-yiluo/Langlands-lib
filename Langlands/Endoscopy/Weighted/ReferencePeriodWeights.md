# Recovering fundamental weights from the two period evaluations

The arithmetic reference calculation for Waldspurger §5.4 uses a logarithm cup with the two period formulas of `DiagramPairPeriods`. The normalization of the distinguished scalar period means that its evaluation on the multiplicative group of the geometric field is the identity. This module proves that these formulas already give the fundamental weights needed for the integral comparison. It is an internal argument about the lattices in the inverse pairing of Mœglin–Waldspurger I.6.3.

## Geometric weights

On an adjoint torus the simple root values can be prescribed arbitrarily, by extension from the simple basis of the root lattice. For a fixed simple coroot on the geometric side take the adjoint logarithm whose corresponding simple root value is the distinguished scalar period and whose other simple root values are the identity. It exponentiates to the identity by `simple_ext`. The left evaluation on this period is a character of the geometric covering torus. The period formula makes it the identity character on the chosen simple coroot and trivial on the others. This gives `PeriodChart.geometricWeights`.

## Dual weights

Let \(t\) be a tuple in the kernel of the product of simple coroots on the complex side. Projection to the adjoint torus gives the multiplicative equations for the Cartan matrix. Applying the adjugate shows that \(t_i^n=1\) for every coordinate, where \(n\) is the absolute value of its nonzero determinant.

Choose scalar logarithms \(a_i\) of the \(t_i\), written multiplicatively. Their simple coroot product is a period \(u\) of the covering exponential. Its \(n\)-th power is the product of the simple coroot periods for the scalars \(a_i^n\). Fix a primitive \(n\)-th root of unity \(\zeta\) in the algebraically closed geometric field of characteristic zero. Take a geometric adjoint point \(v\) whose only possibly nontrivial simple root value is \(\zeta\) in position \(i\). Then \(v^n=1\). Bilinearity gives
\[
  1=\langle u,v^n\rangle=\langle u^n,v\rangle=\chi(a_i^n)(\zeta).
\]
The last step is `test_period`, using the right evaluation formula. If \(a_i^n\) is the \(k\)-th power of the distinguished period, this equality says \(\zeta^k=1\), so \(n\mid k\). The logarithm group has injective nonzero power maps. Thus \(a_i\) itself is an integral period and \(t_i=1\).

This proves injectivity of the simple product. Generation gives surjectivity, and the inverse coordinates give `PeriodChart.dualWeights`. The argument requires no restriction on the prime divisors of the determinant in the residue field.

`ArithmeticPinning.weights` specializes both constructions to the separable closure of the local field. `IntegralReference.ofTori` combines the dual weights with `ReferenceIntegralTransport` to construct the reference from the specified lengths, normalized scalar period, integral model and dual inertia data.
