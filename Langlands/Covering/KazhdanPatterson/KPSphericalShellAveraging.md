# Cancellation of the nonspherical valuation shells

`KPSphericalShellAveragingStatement` concerns an integrable complex-valued function on a nonarchimedean local field, with additive Haar measure and a uniformizer of order one. Suppose the function has value \(S\) on the valuation ring. On a shell of order \(-n(j+1)\), its value is \(q^{-n(j+1)}l^{j+1}S\), where \(n>0\), \(q\) is the residue cardinality and \(|l|<1\). For each remaining negative order, assume some integral unit scales the function on that shell by a constant different from one. The integral is then the volume of the valuation ring times \((1-q^{-1}l)/(1-l)\) times \(S\).

Multiplication by an integral unit preserves both an order shell and additive Haar measure. Its covariance forces the integral of each shell of negative order indivisible by \(n\) to vanish. The proof removes their disjoint union by countable additivity and integrates the surviving shells with `integral_eq_of_shell`.

This extends the shell argument used in Kazhdan and Patterson, *Metaplectic forms*, Proposition I.2.4, to the case where the nonspherical shells vanish after integration by unit character orthogonality.
