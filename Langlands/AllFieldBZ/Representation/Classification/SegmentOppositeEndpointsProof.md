# The decreasing-order descriptions of the segment constituents

`Langlands.AllFieldBZ.Classification.segmentOppositeEndpoints` proves
`SegmentOppositeEndpointsStatement.{uF, uV} F T` for every nonarchimedean local
field package `F` with its topological data `T`. For a segment
\(\Delta=[\rho,\nu^{m-1}\rho]\) of cuspidal rank \(r\) and every actual
supercuspidal representative \(A\) of \(\rho\), write \(I\) and \(J\) for the
normalized upper block inductions of \(A,\nu A,\ldots,\nu^{m-1}A\) in
increasing and decreasing order, respectively. For every supplied smooth
representation \(P\) of \(\mathrm{GL}_{mr}(F)\), the theorem identifies
`IsSegmentSocle Δ P` with `IsIrreducibleHead` of \(J\) at \(P\), and
`IsSegmentHead Δ P` with `IsIrreducibleSocle` of \(J\) at \(P\).
A strong head specifies an irreducible quotient with a kernel shared by all
irreducible quotient maps. A strong socle specifies an irreducible embedding
with an image shared by all irreducible embeddings.

## A strong socle gives a strong head after reversal

The helper `head_of_socle_reversed` starts with a strong socle \(P\) of a
normalized product \(X\) of irreducible smooth factors in positive total rank.
Write \(Y\) for the reversed product and \(\theta(g)=(g^{-1})^{\mathsf T}\).
The admissibility clause of `CuspidalSupport.cuspidalEmbedding` applies to
\(P\), to the factors, and to smooth irreducible quotients when using duality.
The external tensor product of the factors is admissible by
`FiniteTensor.isAdmissible_external`, so
`Parabolic.normalizedInductionAdmissibility` gives admissibility of \(Y\).
Cofinality of compact open subgroups is supplied by
`Langlands.GeneralLinear.compactOpen_cofinal_allFieldBZ`.

`IsIrreducibleSocle.comp_mulEquiv` pulls the socle relation back along
\(\theta\), preserving its image condition.
`productDualReversal` gives \(\theta^* X \simeq Y^\vee\) and
`nonempty_inverseTranspose_contragredient` gives
\(\theta^* P \simeq P^\vee\) by Gelfand–Kazhdan, with \({}^\vee\) denoting
smooth duality. Transport through these equivalences makes \(P^\vee\) a
strong socle of \(Y^\vee\). The lemma `head_of_dual_socle` from
`SegmentHeadExistenceProof` gives \(P^{\vee\vee}\) as a strong head of \(Y\).
It follows the smooth bidual map of \(Y\) by the dual of the socle
embedding to construct a surjection. Separation by smooth functionals
then gives equality of quotient kernels from equality of dual images.
The canonical smooth bidual map of \(P\) is bijective by admissibility,
and `IsIrreducibleHead.of_targetEquiv` transports the resulting strong
head to \(P\).

## The two equivalences

The reversal helper applies to the factors of \(I\) and of \(J\).
When it starts from \(J\), `Fin.rev_rev` restores the original family,
and functoriality of induction gives the isomorphism with \(I\).
`segmentInducedIsoOfRepresented` identifies the increasing product for any
representative witnessing `IsSegmentSocle` or `IsSegmentHead` with \(I\).
These transports preserve equal images for socles and equal kernels for heads.
Any two strong heads of the same product are equivalent by passing
through the canonical head quotient using
`IsIrreducibleHead.nonempty_headEquiv`.

1. A segment socle becomes a strong socle of \(I\) by representative change,
   then a strong head of \(J\) by reversal. Conversely, `segmentSocleExistence`
   gives a strong socle of \(I\) after the same representative change. Its
   reversal is a strong head of \(J\), hence is equivalent to any supplied
   strong head of \(J\). Transport of the strong socle in \(I\) by
   `IsIrreducibleSocle.of_targetEquiv` gives `IsSegmentSocle Δ P`,
   witnessed by \(A\).
2. A strong socle of \(J\) becomes a strong head of \(I\) by reversal, so
   \(A\) witnesses `IsSegmentHead Δ P`. For the other implication,
   `regularCuspidalProductSocle` gives a strong socle of \(J\) because its
   factors represent the reversed members
   (`segmentFactor_isRepresentedBy`), which are distinct by
   `segment_member_injective` and injectivity of `Fin.rev`. This socle is
   smooth because its embedding lands in the smooth product \(J\).
   Reversal makes it a strong head of \(I\). A supplied segment head is also
   a strong head of \(I\) by representative change. The equivalence of these
   heads transports the strong socle of \(J\) to the supplied representation.

## Relation to the literature

Zelevinsky describes these two constituents in *Induced representations of
reductive p-adic groups II. On irreducible representations of GL(n)* (1980),
§§3.1 and 9.1, printed pp. 180–181 and 197, using Proposition 2.10
(p. 180). Section 1.1 fixes an arbitrary nonarchimedean local field.
The Lean proof uses the regular-product socle theorem together with
inverse transpose and smooth duality to relate the two orders.
The registered source is `zelevinsky-1980-induced-ii`, SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
