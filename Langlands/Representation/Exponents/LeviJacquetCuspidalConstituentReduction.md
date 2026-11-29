# Supercuspidal constituents of geometric Jacquet pieces

This module supports the common-constituent to association direction of the
Theorem of Renard VI.5.4. It proves none of the propositions of VI.5.1–VI.5.4
by itself.

The source motivation is David Renard, *Représentations des groupes réductifs
p-adiques*, French edition dated 9 July 2026, VI.5.1–VI.5.4,
printed pp.161–175 / PDF pp.167–181, registered as
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
This is derived internal content. The original uses full intersection
pieces to recover the associated cuspidal inducing data.

For a supplied geometric intersection datum whose source and target
parabolics are both full, `fullIntersectionConjugation` is the actual
isomorphism from the target outer Levi to the source outer Levi. It
composes the inverse of the full target Levi inclusion, the intersection
conjugation and the full source Levi inclusion. Its ambient equation is
conjugation by the original double-coset representative. The inverse
has the reverse equation. The point formula retains the original maps.

`fullPieceCarrierEquiv` evaluates full-parabolic induction at the identity,
then identifies the full-parabolic Jacquet quotient with its original
carrier. The published equivalences include the triviality of both
normalizing modulus characters. `fullPieceCarrierEquiv_representation`
combines their equivariance formulas with the point formula for the
extended conjugation. Thus the piece is the original inducing
representation transported by this precise scheme isomorphism.

`LeviJacquetCuspidalConstituentAssociationStatement` gives the inducing-data
conclusion needed in the proof of VI.5.4: for irreducible supercuspidal
`ρ` on `M` and `σ` on `L`, an actual subquotient occurrence of `σ` in
`r_Q i_P ρ` supplies an element `g`, an isomorphism `M ≅ L` with the
original ambient conjugation equation, and an equivariant linear
equivalence `ρ ≃ₗ[ℂ] σ`. Supercuspidality is written out using all proper
actual rational parabolics. The field universe and inducing carrier
universe are independent; the constituent has the natural carrier
universe `max u v` of induction.

`leviJacquetCuspidalConstituentAssociation_of_geometricLemma` proves this
internal statement from two explicit universal premises: the exact
`RepresentedGeometricLemmaStatement` and the exact
`LeviInductionNoSupercuspidalSubquotientStatement` of VI.5.2. It evaluates
the actual finite functor filtration, extracts a graded quotient
containing `σ`, and transports the occurrence along its specified
natural isomorphism to the corresponding intersection piece. A proper
target intersection parabolic contradicts VI.5.2 and the original
supercuspidality of `σ`. A proper source intersection parabolic has
zero Jacquet carrier by the supercuspidality of `ρ`, so its piece is
zero and cannot contain the nonzero irreducible `σ`. Both intersection
parabolics are therefore full.

The published full-piece irreducibility theorem makes the surviving
piece irreducible. The local private lemma
`iso_of_irreducible_subquotient`, adapted from the proof in
`Aubert/General/CuspidalJacquetFiltrationExtraction.lean`, identifies an
irreducible subquotient of an irreducible object with that object:
the injective arrow into the object is nonzero and hence surjective,
and the resulting nonzero arrow onto the constituent is an
isomorphism. Composing this isomorphism with `fullPieceCarrierEquiv` gives
`σ ≃ₗ[ℂ] ρ` with the actual extended conjugation. Inverting both
equivalences gives the displayed association in the direction
`M ≅ L`, with representative `g = z⁻¹`. The final point calculation
uses the scheme isomorphism identities.

This module proves neither of the two premises. It is an
intermediate deduction, not a proof of VI.5.4.
