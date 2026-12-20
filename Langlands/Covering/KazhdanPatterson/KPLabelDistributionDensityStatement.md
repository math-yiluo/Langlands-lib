# Densities of sums with a common infinitesimal character

`KPLabelDistributionDensityStatement` applies to a second countable Hausdorff real Lie group of Harish-Chandra class with finite-dimensional model space and a Haar measure $\mu$ on its Borel sets. Let $(D_i)_{i\in I}$ be any family of conjugation-invariant complex distributions on the group. Assume that for every central element $z$ of the complex universal enveloping algebra there is a scalar $c_z$ such that
$$
D_i(z f) = c_z D_i(f)
$$
for every index and smooth compactly supported test function. Here $z$ acts by `leftRegularTestEnvelopingAction`. Assume also that $\sum_i D_i(f)$ is summable for every such test.

Then there is a locally integrable function $\Theta$, smooth on the Harish-Chandra regular locus, such that for **every** test the finite subsums converge to
$$
\int_G f(x)\Theta(x)\,d\mu(x).
$$

This is an internal consequence of uniform boundedness on chart tests with fixed compact support and regularity of invariant eigendistributions. It is intended for the density hypothesis of `KPArchRegularPacketStatement` when the indices at a fixed label share central eigenvalues. The summability hypothesis concerns all tests, including tests meeting the singular set. The conclusion makes no assertion about pointwise convergence of individual densities.
