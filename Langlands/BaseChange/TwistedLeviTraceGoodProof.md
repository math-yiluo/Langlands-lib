# Subtracting a trace evaluation from a good form

`twistedLeviTraceGood` proves `TwistedLeviTraceGoodStatement`. If a functional
on distributions on a Levi product is compactly dominated and regular on
induced families, subtracting evaluation at a Schwartz–Bruhat function
preserves both properties.

For compact domination, start with a compact open subgroup `J` witnessing
domination of the original functional. The proof uses
`Hecke.TestFunction.commonCompactOpenBiInvariance` to find a compact open
subgroup `K ≤ J` under which the test is bi-invariant. If the `K`-fixed
space is zero, so is the `J`-fixed space, and the original functional
vanishes on the corresponding irreducible twisted character.
The integrated action of the test has image in the `K`-fixed space,
by `Hecke.integratedAction_range_le_fixedVectors`. Hence the operator
composed with the twisting intertwiner is zero, and its finite-rank trace
vanishes as well.

For regularity, fix an inducing Levi and an admissible irreducible pair
on it. The proof chooses a Haar measure on the inducing Levi and uses
`twistedLeviInductionTransfer` to transfer the test function there. The
same transferred test computes the twisted trace for every σ-invariant
unramified twist whose induced representation is admissible. The twisted
inducing representation is admissible and its intertwiner has the original
underlying linear map. Thus `exists_regular_twistedDistribution_twist`
expresses the transferred trace as a finite linear combination of
evaluations of the unramified character. Regularity of the original
functional gives another such sum. The proof extends both coefficient
functions by zero to the union of their finite index sets and subtracts
them there.

Rogawski's Lemma 11.1(a) establishes goodness of trace forms using finite
support on Bernstein components and regularity of the matrices of a fixed
test on induced families. The Library uses compact-open domination as in
Bernstein–Deligne–Kazhdan §1.2 and obtains regularity by transfer and the
finite character sum on the inducing Levi.

## Sources

- J. D. Rogawski, *Trace Paley–Wiener theorem in the twisted case* (1988),
  Lemma 11.1(a), printed p. 228. Literature ID
  `rogawski-1988-twisted-trace-paley-wiener`, SHA-256
  `86fbe930fc1db80a3a0f279db5d83af85b7e37dc7e041d813ebc9f5fdcb7c274`.
- J. Bernstein, P. Deligne and D. Kazhdan, *Trace Paley–Wiener theorem for
  reductive p-adic groups* (1986), §1.2, printed pp. 180–181. Literature ID
  `bernstein-deligne-kazhdan-1986-trace-paley-wiener`, SHA-256
  `2f422d01982c19c65541cb15297694b573ec517220fe7ecd3c0ec180c8c1e472`.
