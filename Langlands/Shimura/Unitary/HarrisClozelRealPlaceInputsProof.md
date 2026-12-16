# Real-place test pairs for Clozel descent

`Langlands.Shimura.ClozelRealPlace.harrisClozelRealPlaceInputs` proves
[`HarrisClozelRealPlaceInputs`](HarrisClozelRealPlaceInputs.md). For each
natural number `n` it gives `NoncompactPlacePair n ∧ CompactPlacePair n`.
Each conjunct retains its own hypotheses `1 ≤ n`, `StrictAnti κ` and the
conditions on the coefficient representation and its differential. In
particular both implications are vacuous at rank zero.

For fixed `n`, apply `clozelComplexTestReduction` to
`twistedEulerPoincareFunction.{0, 0}` and `twistedEulerPoincareValue.{0, 0}`
at that rank. The result `ClozelComplexTestStatement n` applies to both
signatures. For each signature, coefficient and complex Haar measure it
provides a single complex test `φ`. Its twisted trace against every nonzero
intertwiner of a unitary irreducible representation is nonzero exactly at
the infinitesimal character of `baseChangeWeight κ`. The same `φ` enters
the orbital identities. The choice of `φ` may depend on the signature.

The proof supplies this result to both reductions.

- `clozelNoncompactPairReduction` also takes
  `eulerPoincareOrbital.{0, 0, 0, 0} (clozelNoncompactUnitary n)`.
  At signature `(n−1,1)` the reduction transports the given unitary Haar
  measure to the zero group and uses the resulting Euler–Poincaré function
  scaled by \((-1)^{n-1}/n\). This nonzero factor multiplies the Euler
  characteristic in the trace formula for every `NoncompactRepresentation n`.
  The orbital formulas give association for this pair and the elliptic
  twisted orbital conditions for `φ`.
- `clozelCompactPairReduction` uses the given character
  \(u\mapsto\operatorname{tr}(\xi_K(u))/\mu_U(U(n))\). At signature `(n,0)`
  the unitary scaling factor is one, so association holds with precisely this
  normalized character.

These specializations use the factor \((-1)^{pq}/\binom{n}{p}\) in the
complex test statement. Both reductions retain arbitrary Haar measures and
the common trace density for the centralizers in `IsAssociated`. For the
corresponding packet normalization and matching conditions see Clozel
(1991), §3.4, (3.19), Lemma 3.10 and Corollary 3.11, printed p. 118, and
§4.4, (4.15), printed pp. 125–126. The coefficient here is the one in
cohomology, denoted by \(\xi^\vee\) in Corollary 3.11.

Source `clozel-1991-selfdual-galois`, SHA-256
`9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
