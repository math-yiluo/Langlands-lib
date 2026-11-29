# The all-field identity-cell quotient

`Langlands.AllField.Geometric.identityCellQuotient` proves
[`IdentityCellQuotientStatement`](IdentityCellQuotientStatement.md) at
independent field and representation universes. It takes an arbitrary
nonarchimedean local field with its `LocalFieldData`, a positive rank, two
standard block shapes \(B,C\), and their two supplied intersection
refinements at the identity. It gives a natural transformation from the
normalized \(r_C\circ i_B\) to the identity geometric-piece functor for those
refinements. Each component is surjective on the underlying representation.

The proof uses Zelevinsky's construction in Corollary 1.3, printed p. 171,
of *Induced representations of reductive p-adic groups II. On irreducible
representations of GL(n)*, Ann. Sci. Éc. Norm. Sup. (4) 13 (1980), 165–210.
Section 1.2 on p. 170 identifies the geometric pieces using the two
intersection subpartitions. In §1.3 the identity double coset is placed last
in an ordering with open initial unions, so its piece is a quotient of the
whole representation. The source is registered as
`zelevinsky-1980-induced-ii` with retained PDF SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.

For the closedness step, write \(P_B,P_C\) for the two parabolics and \(K\)
for the integral subgroup. Each \(q\in P_C\) admits \(k\in K\) such that
\(qk\) is upper triangular. This puts \(qk\) in both parabolics, so
\(k\in P_C\) and \(P_Bq=P_Bk^{-1}\). Conversely the image of
\(P_C\cap K\) lies in the identity orbit. The intersection is compact by
[`isCompact_integralRange`](../Parabolic/QuotientCompactProof.md) and
closedness of \(P_C\). Its image is closed in the Hausdorff quotient
\(P_B\backslash\mathrm{GL}_n(F)\).

Bruhat bijectivity gives finitely many double cosets and lets the proof
replace the representatives in an open orbit ordering by minimal
permutation matrices.
`closedOrbitLast` then moves the closed identity orbit to the end while
preserving openness of every initial union. The proof uses the supplied
refinements at that index and chooses standard intersection refinements at
the other indices. The
[normalized graded comparison](ParabolicSupportGradedProof.md) identifies
the last grade of the actual Jacquet support filtration with the geometric
piece for the supplied refinements. The filtration's last step is the
whole composite, so `lastGradedProjection` surjects onto this grade at
every object. Composing it with the natural graded isomorphism gives the
claimed natural quotient.
