# Regular tests for induced occurrences

`Langlands.Endoscopy.Tempered.InducedGermStatement` is a geometric
criterion for the regular tests in the scalar argument of AGIKMS,
Appendix D.2–D.5, pp. 181–195. In particular the ingredients in D.3
and D.5 govern the local character expansion and the normalization in
the comparison of D.4.

Use a characteristic zero nonarchimedean local field \(F\) with a
unitary additive character \(\psi\). The groups \(G,H\) are locally
compact Hausdorff, totally disconnected, sigma compact and
nonarchimedean, with regular two-sided Borel Haar measures \(\mu,\nu\).
For \(P\subset G\), a map \(q:P\to L\), normalizing character \(\delta\)
and subgroup characters \((U,\chi),(N,\xi)\) of \(G,L\), assume the
Bruhat heredity conditions `InducedWhittaker.Cells`. Take a finite
family of admissible irreducible representations of \(L\) with smooth
inflations and Whittaker dimension one whenever generic. For a given
automorphism \(W\) of \(L\), form normalized inductions at its fixed
classes. Use any finite admissible irreducible splittings, counting
all occurrences. Take a finite admissible irreducible target family,
a matching relation on group tests and a finite list of target
subgroup characters.

`GermTransfer` specifies the following inputs.

* The two `GermModel`s give character expansions at the identity,
  homogeneous orbit distributions and the same \(F,\psi\) for the two
  Fourier transforms. The actions are continuous and commute with
  scalars. Both zero fibers decompose as in `OrbitFiber`, with quotient
  orbital distributions.
* At a distinguished source orbit \(a_0\) one has `WhittakerLattices`.
  Each target orbit has the analogous lattice data and individual
  Whittaker multiplicity at most one.
* `WeilData` and `Kottwitz` concern the prescribed forms \(\beta,\beta'\).
  The nilpotent factors have
  \(\Delta(a_0)=\Delta_{\mathfrak w}/\Delta_{\rm opp}\), with pairing one.
  Orbit rows satisfy `CosetVolumes` and `CosetIntegrals`, the latter
  with scalar \(\Delta(a_0)^{-1}\). The rank is common to the two
  dimension formulas. The rows match on chart neighborhoods and admit
  a common contracting ray with the indicated regular slices, with
  factors \(\Delta\) and \(1\), respectively.

Then
\[
 \frac{\gamma_\psi(\beta/2)}{\gamma_\psi(\beta'/2)}
 \,\Delta(a_0)=1,
\]
where the arguments denote the half diagonal quadratic forms. Moreover
there is a `GermComparison` for the original models, orbit, factors,
Weil data and `LieMatches` relation, with the power sequence of the
specified ray and charts satisfying `Realized`. Its `test` gives a
`RegularTest` with these measures and characters. No source occurrence
multiplicity hypothesis is needed. The criterion does assume the
geometric inputs above, including the coset identities and germs.
