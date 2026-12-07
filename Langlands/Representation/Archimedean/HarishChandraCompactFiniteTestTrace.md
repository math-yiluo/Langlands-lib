# Integrated action of tests of finite left translation type

For an admissible Hilbert representation \(\pi\), the integrated action
\(f\mapsto \pi(f)\) is complex linear on smooth compactly supported tests.
The map `integratedActionLinear` bundles this action. Its linearity follows
by taking the Bochner integral of \(g\mapsto f(g)\pi(g)v\) at each vector
\(v\). The weighted orbit is continuous and compactly supported.

Let \(\tau\) be a continuous representation of the subgroup \(K\) on
\(\mathbb C^d\), and let \(F\) be a linear map from \(\mathbb C^d\) to the
test space that intertwines \(\tau\) with left translation. For each
Hilbert vector \(v\), left-translation covariance makes the map
\(w\mapsto\pi(F(w))v\) a \(K\)-intertwiner from \(\tau\) into \(\pi|_K\).
Admissibility makes the space of these intertwiners finite dimensional.
Evaluating them at \(u\in\mathbb C^d\) therefore gives a finite-dimensional
subspace containing the range of \(\pi(F(u))\).

`finiteDimensional_range_integratedAction_of_leftType` proves this range
bound. The range is a finite-dimensional Hilbert space, and the operator
factors as its range restriction followed by inclusion.
`isTraceClass_integratedAction_of_leftType` applies finite-dimensional
trace compression to this factorization.
