# Prescribing finitely many germs of a test in a common kernel

`Langlands.Stabilization.Ordinary.Local.FinitePlaceGermLiftingStatement`
concerns the central-character tests and normalized orbital integrals of
[LocalOrbital](../../../Endoscopy/Global/LocalOrbital.md) at a finite place
of a number field. Take `LocalTestData` \(H\), orbital measures and
convergence as there, and write \(A\) for the ordinary orbital family.

On each component take a continuous map \(\pi_i\) from the group of
points to a locally compact totally disconnected Hausdorff space \(Y\).
Require invariance under conjugation and under the specified central
group, and let \(p\) be its restriction to the strongly regular indices.
A germ of a test class at \(c\in Y\) is its image modulo \(V_A(c)\), the
subspace of classes with zero normalized orbital integrals over some
neighborhood of \(c\).

Fix a finite subset \(S\subset Y\) and finitely many transfer maps
\(T_j:A.Q\to B_j.Q\) with target invariants \(q_j\) valued in \(Y\).
Each matching row has its support over the invariant of its target index.
The target evaluations used determine the target quotient and detect
vanishing in its local test quotient at each member of \(S\).

For prescribed classes \(f_c\in A.Q\) indexed by \(Y\), only the values on
\(S\) matter. The following conditions are equivalent.

* For every \(c\in S\) and every \(j\), \(T_j f_c\in V_{B_j}(c)\), using
  \(q_j\) for the target germ.
* There exists a single function \(g\in H.\mathrm{Test}\) such that every
  \(T_j[g]=0\) in the full target quotient and
  \([g]-f_c\in V_A(c)\) for all \(c\in S\).

This is a finite-place localization argument for the cuspidal tests in
Arthur, *A stable trace formula III*, §3, pp. 31 and 36. One can include
proper constant terms with the stated matching properties, and stable
projection when the invariant is also constant on the relevant geometric
classes. The argument uses the central-character convention of *A stable
trace formula I*, §1, pp. 17–18. No bound on the dimension of a local test
quotient or on the number of orbits over an invariant is needed. The
existence of the specified maps and invariants is a hypothesis.
