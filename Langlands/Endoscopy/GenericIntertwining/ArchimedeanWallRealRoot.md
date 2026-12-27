# Normalization for a real split root

`Wall.RealRootData` collects sufficient rank-one hypotheses for the same-Levi comparison of AGIKMS, Appendix A.6, p. 151. This is an internal specialization to a standard additive character and a single real Weil character with zero radial exponent.

Fix a lift $w$ from $P$ to $Q$, lifts $a,b$ from a common reference parabolic $S$, root bases $B$ at $S$, an inducing representation $\sigma$, spectrum $D$ and split direction $H$. The data specify a positive grade $n$, a real character $\chi$ with exponent zero, and the identity $D=\mathrm{signSpectrum}(n,\chi)$ with the exponent proof understood. They include a continuous homomorphism $\iota$ from $\mathrm{SL}_2(\mathbb R)$ satisfying `RootMap` for $nH$. In particular $w$ has identity representative, rotations map into the maximal compact subgroup, upper and lower unipotents map into the radicals of $P$ and $Q$ respectively, and the split diagonal has direction $nH$. Each inversion basis has just one vector. Their exponentials are the images of the lower unipotent at $1$ and the upper unipotent at $-1$, in forward and reverse order. Finally $\iota(-I)$ comes from a Levi element acting by $\chi(-1)$.

## Line tests and normalization

Assume $\sigma$ is irreducible and unitary. Suppose $H$ is trace dual to a linear form $\alpha$, the inversion set is nonempty, and every inversion lies in the real span of $\alpha$. `RealRootData.tests` proves `HasLineTests` with both measures given by `B.rootVolume` at scale one. The proof proceeds as follows.

* `halfTurn` evaluates the central character to obtain the required parity of the circle action.
* `exists_refinements` supplies opposite parabolics in the wall Levi. The split line is unchanged by multiplying $H$ by $n$. `measured_rootVolume` identifies the two coordinate measures, and `RootMap.rho` computes both half-sums in these coordinates as one.
* The exponential measures satisfy the quotient measure laws and are finite on compact sets. Irreducibility and unitarity give admissibility and the two meromorphic continuations. The two cotangent charts now give `CotangentChart.signTests`. The unnormalized product in either order has the **reciprocal** of the density at the graded parameter as its scalar on the test sets.

If $a,b$ have identity representatives and $B$ is Cartan paired, `RealRootData.normalize` proves `HasNormalization` for these same measures. Indeed, $H=0$ would force $\alpha=0$ and hence every inversion to vanish. The nonzero direction and line tests then give the result by `RootBases.normalize_of_tests`.

## Adjacent chambers

`RootSpectrum.RealRoots` asks for these data at every oriented crossing between chamber labels, using the indicated blocks, transported inducing representation and axis. Under `TraceAxes`, `RealRoots.wallTests` derives `WallTests` at scale one for irreducible unitary data. The crossing loses its defining direction, so `inversions_nonempty` applies. `traceAxis` supplies the dual form and the alignment of the inversions. This implication leaves the existence of compatible root homomorphisms, basis vectors and character identifications as hypotheses.
