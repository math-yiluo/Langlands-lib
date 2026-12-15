# Index and Euler–Poincaré tests on the Harris similitude group

`Langlands.Shimura.KottwitzReal.harrisKottwitzIndexRealTests` proves
[`HarrisKottwitzIndexRealTestsStatement`](HarrisKottwitzIndexRealTests.md)
by supplying all fifteen arguments of
[`harrisKottwitzIndexRealTestsReduction`](HarrisKottwitzIndexRealTestsReductionProof.md).
The coefficient space `W` is finite-dimensional over `L`. The proof obtains
`Module.Finite ℚ A` from `D.finite_rat` and sets `S = harrisNormOneRealReductive D C`.
The five universes `u, v, w, a, h` of the statement remain independent.

## Substitutions

* On `S`, `eulerPoincareOrbital` and `indexFunction` both use `.{w,w,h,0}`.
  The Hilbert representation varies in universe `h`. The finite-dimensional
  coefficient has a Euclidean realization in universe `0` even when `W`
  lies in universe `a`. The next inputs are `dolbeaultInfinitesimalCharacter`
  at `.{w,w,h,0,0}` and `harrisStableOrbitalEllipticLimit D C ρ`.
* `harrisNormOneScopeStatement` supplies the connectedness and zero-group
  conditions under the rank alternative. `harrisNormOneHermitianGrading`
  and `harrisNormOnePair` identify the grading and the Harish-Chandra pair.
  `harrisNormOneRepresentation` at `.{u,v,w,h}` transports the Haar measure,
  representations and traces. `harrisNormOneCoefficient` realizes the
  coefficient. `harrisNormOneModuleComparison` at `.{u,v,w,a,h}` and
  `harrisNormOneCohomologyComparison` at `.{u,v,w,a,h,0}` identify the
  actions on finite vectors and the Euler–Poincaré number.
* `hermitianDualKType` at `.{w,w,0}` on `S` supplies the compact type in the
  dual coefficient annihilated by the negative part of the grading.
  `harrisNormOneCompactCharacter` at `.{u,v,w,a,0}` computes its Weyl sum.
  `harrisNormOneRegularOrbital` transports regular orbital integrals, and
  `harrisNormOneTestFunction` extends the functions along the positive split
  centre with the coefficient character.

## Common normalization

For each Haar measure on the norm-one slice, the reduction uses that same
measure for both tests. At a regular elliptic element the index sum recovers
the coefficient trace. The unscaled Euler–Poincaré sum has one copy of this
trace for each of the \(n\) diagonal orders. Scaling the second function by
\(1/n\) therefore gives the same stable value. The elliptic limit and
nonelliptic vanishing give the two stable formulas on all semisimple classes
with the prescribed class measures.

On representations with inverse central character, the first trace is an
integer index and the second is the alternating sum of the dimensions of
the relative cohomology groups divided by \(n\). These groups are
finite-dimensional in every degree. Away from the dual infinitesimal
character the Dolbeault criterion kills the index and Wigner's lemma gives
vanishing of the relative cohomology.

## Sources

* R. E. Kottwitz, *On the λ-adic representations associated to some simple
  Shimura varieties*, Invent. Math. 108 (1992), §3, pp. 658–659, Lemmas
  3.1–3.2. The stable orbital values and the averaged cohomological trace
  motivate the two formulas. Kottwitz uses a packet average with denominator
  \(N\). The Harris calculation above obtains the normalization directly from
  the compact orders.
  Source `kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
  `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
* J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math.
  Ann. 291 (1991), §2, pp. 609–610 for the index, §3, Proposition 5, p. 611
  for the index trace, and §7, Proposition 12, pp. 615–616 for the Lefschetz
  trace specialized to the identity automorphism.
  Source `labesse-1991-pseudo-coefficients-tres-cuspidaux`, SHA-256
  `dd9de6d6e201eba79be88239c926c698a815a3a1a4712f3308437b153fc7926a`.
