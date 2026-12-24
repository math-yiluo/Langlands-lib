# The component character on a full even orthogonal parabolic

`EvenParabolicSignStatement` is a matrix consequence of the Levi decomposition used for the determinant twist. Its application is to the paired extension and the distinction between tests on the full group and on its identity component in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.7 p. 24, §1.10 pp. 29–30 and Appendix D.2 p. 182. The statement isolates the character on parabolic elements needed by `ExtensionDeterminantStatement`.

Let `G` be in group coordinates for the full even orthogonal group of dimension $2m+2$, with its specified open identity subgroup corresponding to the special orthogonal group. Suppose the parabolic model `P` maps into the standard parabolic of a flag `s`. The second factor of the Levi model is `H`. The hypotheses specify two cases.

* For a split flag with a wing and last cut different from $m$, `H` is trivial. This includes the residual $O(0)$ convention.
* For a flag with no wing or last cut equal to $m$, identify `H` with the full orthogonal group of dimension $2(m-\mathrm{last})+2$ and its identity subgroup with the special group. The projection in the matrix parabolic must agree with the model's residual projection in the coordinates of `IsFullBlockLeviProduct`. The GL coordinates can be arbitrary. This includes a residual binary plane.

There exists a multiplicative character into the complex units taking value $1$ on the identity subgroup and $-1$ outside. Every character with these values has open kernel. On each element of `P` it equals $1$ or $-1$ according as the residual projection belongs to `H.identity` or lies outside. The hypotheses concern the groups and coordinate maps alone. No compatibility of an intertwining operator with the twist is asserted here.
