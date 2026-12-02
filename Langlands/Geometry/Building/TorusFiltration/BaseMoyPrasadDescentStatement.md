# Descent implication for the torus Moy–Prasad isomorphism

`MinimalCongruentBaseMoyPrasadDescentStatement` expresses the torus case of the
descent step at the end of the proof of Kaletha–Prasad, *Bruhat–Tits Theory: A
New Approach* (2023), Theorem 13.5.1 (1), printed p. 476 (PDF p. 507). It is an
implication between three Library propositions in the same arbitrary universe.

- `MinimalCongruentCohomologyStatement` is the vanishing statement of corrected
  Corollary B.10.14. Its degree-one, positive-depth case supplies base-field
  representatives of fixed classes on the point side.
- `MinimalCongruentMoyPrasadBijectiveStatement` gives bijectivity of the
  homomorphism in Proposition B.10.16 for `1 ≤ r ≤ s ≤ r + ⌊r⌋`.
- `MinimalCongruentBaseMoyPrasadStatement` is the resulting isomorphism over the
  base local field in the three depth ranges of Theorem 13.5.1 (1). Both
  filtrations over the base field are inverse images of those over the maximal
  unramified extension.

Kaletha and Prasad reduce the descent of the equivariant isomorphism to
identifying the fixed points of the two quotients over the maximal unramified
extension. They describe both identifications in terms of degree-one
vanishing. The implication uses their point cohomology statement and leaves
the proof of the Lie algebra identification to the deduction. The correction
to Corollary B.10.14 and the Galois stability remark appear on p. 50 of the
authors' corrections dated 1 November 2024.
