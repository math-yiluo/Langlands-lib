# A weighted upper bound for integrals over differentiable images

`WeightedImageJacobianStatement` uses additive Haar measure on a finite-dimensional real normed vector space with its Borel σ-algebra. Let \(f\) be a measurable self-map, let \(s\) be measurable, and assume that \(D_x\) is a derivative of \(f\) within \(s\) at each \(x\in s\). For any measurable extended nonnegative weight \(g\), the integral of \(g\) on \(f(s)\) is bounded by the integral of \(|\det D_x|g(f(x))\) on \(s\).

The proof applies the image measure inequality to the intersection of the source set and the preimage of a measurable target set. This gives a measure inequality between the restriction to the image and the pushforward of the Jacobian density. Integrating the weight against that inequality gives the result.
