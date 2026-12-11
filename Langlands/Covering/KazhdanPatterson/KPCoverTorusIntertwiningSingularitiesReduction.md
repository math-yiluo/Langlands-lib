# Reduction of level-uniform torus intertwining singularities

`kpCoverTorusIntertwiningSingularitiesReduction` proves
`KPCoverTorusIntertwiningSingularitiesStatement` from
`KPStarSelectedEntireAtCovolumeOneStatement`. The latter quantifies
`KPStarSelectedEntireContinuationStatement` over the cover data at
a covolume-one Haar measure and a faithful coefficient character.

For the standard Borel and compact in ranks at least two,
`kpStandardBorelTorusContinuation` applies the rational power-center
model and the Euler factorization of Kazhdan–Patterson §II.1,
pp. 107–110. The indicial variable for the root \(i<j\) is
\(s=n(\nu_i-\nu_j)\). The completed Hecke numerator, the zeros of the
shifted completed denominator, and the shifted archimedean Gamma poles
give discrete exceptional sets. At a selected finite place the poles
of the shifted unramified factor for a root Hecke character
\(\chi\) with \(|\chi|=\|\cdot\|^\beta\) lie on
\(\operatorname{Re}s=-1-\beta\). The selected places can include any
additional finite places required by the section's level. Their
progressions can accumulate on the whole vertical line. Including that
line in each root's exceptional set controls every finite level by a
closed nowhere dense set. In ranks zero and one the positive root
index is empty and the identity permutation acts as the identity on
the inducing sections.

Kazhdan–Patterson, Proposition I.6.1, pp. 101–102, states the
archimedean continuation by reciprocal local factors and omits the
rank-one calculation. Kudla–Rapoport–Yang, Proposition 14.1(iii),
pp. 945–946, compute the real double-cover integral for the weight
\(\ell\equiv 3/2\pmod 2\). Pantano–Paul–Salamanca-Riba, §5.2,
pp. 29–31, equations (5.16)–(5.26), give the real rank-one reduction
and Gamma quotients for the two weights. The Gamma regularization
results provide the corresponding one-variable pole control. The
identification of the reciprocally regularized selected-place
integral with an entire numerator is the analytic input of the
reduction.

`kpStandardBorelAllTargetsContinuation` extends the permutation
operators to every target presentation on this domain.
`kpCoverBorelSourceContinuation` transfers the standard source to
the given split torus Levi. It picks finitely many roots of the
unipotent radical with nonzero root functionals and transports
the exceptional sets by the corresponding nonzero scalings.
An adelic conjugator sends the given maximal compact onto the
standard one. Lifting its inverse to the cover gives the compact
transport in `coverTorusIntertwiningCompactConjugation`, which
preserves the root hyperplane complement and the smooth target
section values.
