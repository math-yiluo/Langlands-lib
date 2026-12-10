# Square integrability of irreducible constituents of right translation

Let \(G\) be a second-countable topological group with its Borel measurable
space and an \(s\)-finite measure \(\mu\) invariant under left translation,
right translation and inversion. `RightRegularSquareIntegrabilityStatement`
asserts that every Hilbert matrix coefficient of an irreducible unitary
representation \(\pi\) belongs to \(L^2(G,\mu)\) if there is a nonzero bounded
intertwiner \(T\) into right translation on \(L^2(G,\mu)\).

The proof `rightRegularSquareIntegrability` derives this criterion by testing
right translates of \(Ty\) against indicators of finite-measure sets. Choose
\(y\) with \(Ty\ne 0\) and a measurable set \(s\) of finite measure such that
\(\int_s Ty \,d\mu\ne 0\). For \(x=T^*\mathbf 1_s\), adjointness and
intertwining give
\[
  \langle x,\pi(g)y\rangle=\int_s (Ty)(zg)\,d\mu(z).
\]
At the identity this coefficient is nonzero. Hölder's inequality on \(s\)
bounds its squared norm by \(\mu(s)\int_s |(Ty)(zg)|^2\,d\mu(z)\).
Tonelli's theorem and left invariance then bound the integral over \(g\)
by \(\mu(s)^2\|Ty\|_{L^2}^2\). The theorem
`Langlands.Archimedean.memLp_two_coefficients_of_one` propagates square
integrability to every pair of Hilbert vectors.
