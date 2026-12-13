# Local integrals and pointwise bounds

Let \(F(x,t)\) be complex valued, continuous in \(t\) for each \(x\).
Suppose that for arbitrarily small compact neighborhoods \(s\) of \(y\),
the functions \(x\mapsto\int_s F(x,t)\,d\mu(t)\) lie in a common
finite-dimensional complex space \(V\). The measure is Borel, finite on
compacts and positive on nonempty open sets, and the parameter space is Hausdorff.
Then `exists_localIntegral_bound` gives, for each fixed compact neighborhood
\(K\) of \(y\), a constant \(C\ge 0\) independent of \(x\) such that
\[
  |F(x,y)|\le C\int_K |F(x,t)|\,d\mu(t).
\]

This elementary consequence of finite dimensionality is useful when the
integrals are averages of translates. `functionsBoundedBy` is the subspace
of functions satisfying a bound by some nonnegative constant times a given
weight. Use the integral over \(K\) as weight. Its associated subspace
intersected with \(V\) is finite dimensional and hence closed for pointwise
convergence. For the indicated neighborhoods inside \(K\) the unnormalized
integrals satisfy the bound with constant one, so the normalized averages
also belong to the intersection. They converge pointwise to \(F(\cdot,y)\)
as the neighborhoods shrink, by continuity and convexity of closed balls.
This proves membership in the intersection without a uniform bound on the
normalizing constants.
