# Common generic counts from principal transfer

AGIKMS, Corollary D.1.3, pp. 180–181, uses principal transfer for
singletons. For the regular comparison in Appendix D.3, pp. 183–188,
one can also use principal transfer on a larger factor packet to count
its generic members. `PrincipalCountsStatement` gives a conditional
criterion for a common positive count, with no claim of uniqueness.

Take a packet table \(B\), transfers \(D\), a presented key \(x\) with
tempered parameter, and a connected classical packet \(X\) whose full
packet at its base datum equals the table packet. Assume ECR1 at \(x\).
Let \(w_r\) be any family of Whittaker data on \(X.G\).

`CountTests` requires a table chart at the base datum and a topological
group identification with the group of the principal twisted trace. It
uses a single ordinary germ model with orbital measures, a sequence of
scaled charts along a contracting ray, and compatibility with the outer
projection in the even orthogonal case. For each \(r\) some regular
index must satisfy `GermModel.AtOrbit` for \(w_r\), including support
separation, the Whittaker lattice hypotheses and individual multiplicity
at most one. The indices may repeat.

For the projected principal matching relation and the projected regular
chart require `AdjointTests` and `Detects` as in
[`TableDetection`](TableDetection.md). In particular the adjoint tests
act transitively on the regular indices, and bounded combinations of
chart tests match tests with nonzero twisted trace cofinally.

Then a single positive integer \(n\) satisfies
\[
 \#\{i:\operatorname{Hom}_{U_r}(\pi_i,\chi_r)\ne0\}=n
\]
for every \(r\). This applies to the specified family only and does not
require a chart for any additional Whittaker data.
