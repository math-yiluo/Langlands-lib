# Induction in stages through a larger zero Levi

Let \(P\) and \(S\) be parabolic pairs with
\(\mathfrak a_P\subseteq\mathfrak a_S\). Let \(Q\) be the relative
parabolic pair of the zero Levi of \(P\) defined by
`ParabolicPair.zeroLeviParabolic`. The original coefficient representation
of \(S\) acts on the zero Levi of \(Q\) by the canonical subgroup
identification. The inner and outer exponents are the restrictions of
the original exponent to \(\mathfrak a_Q\) and \(\mathfrak a_P\),
respectively.

If the regular element of \(P\) lies in the closed positive chamber
for \(S\), `exists_zeroLeviParabolicInductionEquivalence` composes the
compact-picture isometry from \(S\) to the refinement of \(P\) by \(Q\)
with the isometric induction-in-stages equivalence. If the inner
induction is an orthogonal sum, induction by \(P\) preserves the
orthogonal sum. For a unitary original induction, a commutant dimension
bound by the number of these summands forces each lifted summand to be
irreducible. This is the conclusion of
`zeroLeviParabolicInduction_isOrthogonalSumOf_of_commutant_bound`.

The comparison implements the induction-in-stages step used in
Shelstad, *Orbital Integrals, Endoscopic Groups and
L-Indistinguishability for Real Groups* (1983), §3.7, including the
restriction of the exponent to the smaller split component.
