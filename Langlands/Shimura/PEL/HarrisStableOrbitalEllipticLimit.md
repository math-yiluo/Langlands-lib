# The elliptic limit in Kottwitz's Lemma 3.1 for the Harris group

`harrisStableOrbitalEllipticLimit` proves
`HarrisStableOrbitalEllipticLimitStatement` from
`Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction`.
For every finite-dimensional algebraic coefficient `ρ`, a test function with
Kottwitz's stable orbital values at every regular semisimple point has the
prescribed value at every elliptic semisimple point, for every choice of
stable-class measures there.

The proof applies `harrisShelstadEllipticLimitReduction D C ρ` to
`harrisShelstadEllipticLimit D C`. The latter derives Shelstad's limit
formula for the Harris group from the unitary Cartan formula. The reduction
approximates the given point by regular elliptic points with the same
multiplier. At these points the compact-form sign is \(1\), so the
regular stable orbital values multiplied by their compact-form masses equal
the coefficient traces. Continuity of the trace and uniqueness of the limit
identify the trace at the given point with its signed, mass-weighted
stable orbital value. The sign squares to \(1\) and the mass is positive,
which gives the equality with the sign and volume in the stated normalization.

## Sources

- R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665, Lemma 3.1 and its proof,
  printed p. 659 (PDF p. 7).
  [Original article](https://doi.org/10.1007/BF02100620)
- D. Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability
  for real groups*, Journées Automorphes, Publ. Math. Univ. Paris VII 15 (1983),
  Lemma 2.9.3, printed p. 2.20 (PDF p. 24).
  [Original article](https://sites.rutgers.edu/diana-shelstad/wp-content/uploads/sites/189/2019/11/shelstadorbintegendoslindist.pdf)
