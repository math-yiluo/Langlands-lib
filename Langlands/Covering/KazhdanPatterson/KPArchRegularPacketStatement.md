# Detecting a packet by regular archimedean tests

`KPArchRegularPacketStatement` gives a variant of `KPOrdinaryPacketDetectionStatement` in which the word comparison is required only on regular archimedean pairs. It uses the pure archimedean subgroup of a rank-two cover of twist zero, with a finite-dimensional real Lie group atlas and Haar measure. A pair consists of a smooth compact anti-genuine covering test with regular semisimple projected support at every infinite place, and a smooth compact ordinary kernel given by `kpArchRegularPullback`.

Let $B(t)$ be the projected correlation `kpArchTestSquare`. The covering fibre has indices $k$ with labels $d_k$, finite test values $a_f(k)$ and archimedean values $P_k(b)$. Assume each $P_k(B(t))$ is a `KPManifoldTraceFactor`, and that some finite test has nonnegative integral values on the fibre with a positive value on the distinguished index. For each real label $r$ and test $f$, assume there is a locally integrable density $\Theta_{r,f}$ such that for every anti-genuine test $b$ the sum
$$
  \sum_{k:d_k=r} a_f(k) P_k(b)
  = \int b(x)\Theta_{r,f}(x)\,d\nu(x)
$$
converges over finite subsets. This hypothesis concerns the aggregate on the specified fibre. Existence of individual character densities alone does not give it.

Take an orthogonal decomposition of the ordinary discrete spectrum and assume `KPRankTwoLocalResidualStatement`. For each label, finite test and regular pair, suppose the ordinary operator is outside fixed with trace-class discrete compression. The assumed covering word expansion has the given labelled weights on the prescribed fibre and differs from the ordinary word traces by a `LineTrace`.

Then some actual ordinary summand has the specified outside eigenvalues and positive real compression trace for a regular pair at the distinguished label. There are isobaric parameters for these eigenvalues and a common linear spectrum on a singleton. If on all regular pairs this summand's compression weight is supported at one real label and factors there into a fixed unit phase, a finite test value and a covering character whose projected squares are a `KPManifoldTraceFactor`, then `KPDiscreteSquareComparison` holds with this one ordinary term.

The argument combines spherical isolation by `KPSignedPacketMomentStatement` with the finite-dimensional interpolation principle from regular cutoff convergence. Interpolation preserves the aggregate integral first, then both this integral and the proposed character. `KPOrdinaryPacketMultiplicityStatement` identifies the same ordinary summand for all these comparisons. The statement leaves both the regular word identity and the density hypothesis as inputs.
