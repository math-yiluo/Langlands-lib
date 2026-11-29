# The actual graded GL induction ring over a nonarchimedean local field

`Langlands.Aubert.LocalFieldGraded.inductionRing` puts a commutative
ring structure on the direct sum of the exact Grothendieck groups of
actual smooth finite-length complex representations in all natural
ranks. Its product between ranks \(a\) and \(b\) lands in rank \(a+b\).
On actual representation classes it is normalized induction from the
external tensor representation on the upper-block Levi. The unit is
the class of the trivial line of \(\mathrm{GL}_0\).

The construction takes finite length and separate exactness from
`localFieldBinaryProductExactLength`. Associativity and both unit
laws come from `localFieldGradedAssociativeUnit`, and commutativity
comes from `localFieldGradedCommutativity`. Bilinearity gives the
distributive and zero identities. The construction applies to every
supplied nonarchimedean local field without further premises.

The transitive type and value closure through `Langlands` modules reaches
88 constants in 14 classification modules through the finite-length and
ring-law proofs.
Their substantive inputs are all-field irreducible-product finite length,
cuspidal embedding for admissibility and the smooth-duality comparison
for normalized products. The remaining dependencies there concern
block shapes, finite length, irreducibility and constituent transport.
The ring construction uses no Langlands quotient or multisegment
classification theorem.

- `zelevinsky-1980-induced-ii`, SHA-256
  `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`,
  §§1.7 and 1.9, printed pp. 172–174.
