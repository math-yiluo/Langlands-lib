# The reverse-product map for a linked pair

`linkedSegmentSocleReverseProductQuotientHom` proves
`LinkedSegmentSocleReverseProductQuotientHom.{uF,uV} F T` for every
nonarchimedean local field package \(F\) and its topological data \(T\).
If \(\Delta'\) precedes \(\Delta\), the map has source
\(Z(\Delta)\times Z(\Delta')\). It is a nonzero equivariant linear map to
each supplied realization of \(Z(U)\times Z(J)\), where \(U\) is the union
and \(J\) is the intersection. The target is just \(Z(U)\) when the
intersection is empty.

For juxtaposed segments, induction in stages and
`segmentOppositeEndpoints` make the source a quotient of the decreasing
cuspidal induction for \(U\). The source is nonzero and of finite length,
so it has an irreducible quotient. This quotient is the head of the
decreasing induction and hence isomorphic to \(Z(U)\). The proof uses
`segmentSocleExistence` to choose a socle for \(U\), then identifies its
one-block induction with the supplied target.

For overlapping segments, write \(\Delta'=[a,b]\) and
\(\Delta=[c,d]\) on their common integral twist line, with \(a<c\le b<d\).
Cut \(\Delta'\) into \(P=[a,c-1]\) and \(J=[c,b]\).
`divisibleBlockSegmentJacquet` identifies the normalized Jacquet module of
\(Z(\Delta')\) for the corresponding cut with \(Z(P)\boxtimes Z(J)\).
The source and target parabolics have the common identity refinement of
sizes \(\deg\Delta,\deg P,\deg J\). `identityCellQuotient` gives a
surjection from the Jacquet module of the source onto the identity piece.
Refined Jacquet restriction, transport of the Levi action and refined
induction identify that piece with
\((Z(\Delta)\times Z(P))\boxtimes Z(J)\). The juxtaposed quotient for
\(P,\Delta\) and the isomorphism between the two realizations of the
intersection socle give a surjection from the piece to the target tensor
on the Levi. The target tensor is nonzero, and first adjointness gives
the desired nonzero map to its normalized induction.

The theorem applies `linkedSegmentSocleReverseProductQuotientHom_of` with
the published proofs of the four inputs named above.
[Proof reduction](LinkedSegmentSocleReverseProductQuotientHomProof.md)

- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II*
  (1980), `zelevinsky-1980-induced-ii`, SHA-256
  `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
  Proposition 4.6, printed pp. 185–186, gives the juxtaposed quotient in
  step (1) and the overlapping quotient construction in step (2).
  [Original edition](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)
- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of
  reductive p-adic groups I* (1977), `bernstein-zelevinsky-1977-induced-i`,
  SHA-256 `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`.
  Section 2.3(b)–(c), printed p. 446, gives first adjointness and
  transitivity of normalized induction.
  [Original edition](https://www.numdam.org/item/ASENS_1977_4_10_4_441_0/)
