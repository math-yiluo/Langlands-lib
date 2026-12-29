# Cyclic norm correction of a reference splitting

The reference comparison for Mœglin–Waldspurger I.6.3 (13), p. 164, involves a splitting that must extend locally constantly. This module gives a group-theoretic criterion for that extension. It refines `ReferenceInertiaSplitting` for a cocycle \(f\) with both mixed terms trivial on the kernel of the integral degree. Write \(\phi\) for a degree-one element and \(s\) for its lift with scalar one.

For an inertia-fixed coefficient \(b\), `liftBy` replaces \(s\) by the lift with scalar \(b^{-1}\). Induction shows that its \(n\)-th power has scalar
\[
  \operatorname{scalar}(s^n)\bigg/\prod_{i=0}^{n-1}\phi^i b,
\]
where \(\phi^i b\) denotes the action. The new lift carries the canonical inertia section through conjugation. This property is stable under inverses and products. Multiplying its degree powers by the canonical lifts of the residual inertia elements therefore gives a multiplicative section. Its scalar depends only on the degree, with multiplication law `component_law`.

Suppose the displayed scalar is one and \(f(g,\phi^n)=1\) for every \(g\). The scalar of the integral powers then has period \(n\). `extends_primitive` takes its inverse as the coboundary primitive, using the degree modulo \(n\) to extend it along the given projection. The cyclic norm identity and extension of the degree modulo \(n\) are hypotheses of this criterion.
