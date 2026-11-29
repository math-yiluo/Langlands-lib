# Existence of the local-field special segment head: proof

The module
`Langlands.AllFieldBZ.Representation.Classification.SegmentHeadExistenceProof`
proves `Langlands.AllFieldBZ.Classification.SegmentHeadExistenceStatement`
as the theorem `Langlands.AllFieldBZ.Classification.segmentHeadExistence`.
It holds for every nonarchimedean local field `F : LocalFieldPackage.{uF}`
with its topological data `T`. The theorem has the unapplied type
`SegmentHeadExistenceStatement.{uF, uV} F T`. The universe `uF` of the
field and the universe `uV` of the carriers of the supercuspidal
representations stay independent, as in the statement. The module also
proves the general helper
`Langlands.AllFieldBZ.Classification.head_of_dual_socle`, described below.

## What is proved

Let \(\Delta = [\rho, \nu^{m-1}\rho]\) be a segment (`Segment`). Here
\(\rho\) is a cuspidal datum of rank \(r\), that is, an isomorphism class of
irreducible supercuspidal representations of \(\mathrm{GL}_r(F)\). The
segment has length \(m \ge 1\) and members \(\nu^i\rho\)
(`Segment.member`), where \(\nu = |\det|\). The theorem gives a smooth
representation \(\pi\) of \(\mathrm{GL}_{mr}(F)\), with carrier in
`Type (max uF uV)`, such that `IsSegmentHead Δ π` holds. That is, for some
actual representative \(A\) of \(\rho\):

- \(\pi\) is irreducible, and there is a surjective intertwiner \(q\) from
  the normalized upper block induction
  \(A \times \nu A \times \cdots \times \nu^{m-1} A\)
  (`segmentInduced Δ A`) onto \(\pi\);
- every surjective intertwiner \(q'\) from this induction onto an
  irreducible representation, with carrier in `Type (max uF uV)`, has the
  same kernel as \(q\).

This is `Langlands.Classification.IsIrreducibleHead` for the actual induced
representation. The statement chooses no quotient, and the kernel equality
covers every irreducible quotient map.

## The helper `head_of_dual_socle`

Let \(G\) be a topological group whose compact open subgroups are cofinal
among its open subgroups. Suppose that every irreducible smooth
representation of \(G\) with carrier in the universe `uV` is admissible.
Let \(\rho\) and \(\pi\) be admissible representations with carriers in
`uV`, and suppose that \(\pi\) is an irreducible socle
(`IsIrreducibleSocle`) of the smooth contragredient \(\tilde\rho\). Then
the smooth contragredient \(\tilde\pi\) is an irreducible head
(`IsIrreducibleHead`) of \(\rho\). The proof has four steps.

1. **Irreducibility of duals.** If \(\sigma\) is admissible and
   irreducible, then \(\tilde\sigma\) is irreducible
   (`isIrreducible_smoothContragredient_iff_of_bidual`). This uses
   injectivity of the canonical map to the smooth bidual for smooth
   representations (`smoothBidual_injective_of_compact_cofinal`) and its
   surjectivity for admissible ones
   (`smoothBidual_surjective_of_compact_cofinal`).
2. **The quotient map.** Let \(j : \pi \to \tilde\rho\) be the socle
   embedding. The map \(q\) is the canonical map
   \(\rho \to \tilde{\tilde\rho}\) followed by the dual
   \(j^\vee : \tilde{\tilde\rho} \to \tilde\pi\). The first map is surjective
   because \(\rho\) is admissible. The second is surjective because \(j\)
   is injective and smooth functionals extend along injective maps of
   smooth representations
   (`contragredientMap_surjective_of_injective_of_compact_cofinal`).
   By step 1, \(\tilde\pi\) is irreducible.
3. **Equal dual images.** Let \(r : \rho \to \sigma\) be a surjective
   intertwiner onto an irreducible \(\sigma\). Then \(\sigma\) is smooth
   (`isSmooth_of_surjective`), hence admissible by hypothesis, and
   \(\tilde\sigma\) is irreducible. The dual \(r^\vee : \tilde\sigma \to
   \tilde\rho\) is injective (`contragredientMap_injective_of_surjective`).
   Likewise \(q^\vee : \tilde{\tilde\pi} \to \tilde\rho\) is injective, and
   \(\tilde{\tilde\pi}\) is irreducible because \(\tilde\pi\) is admissible
   (`isAdmissible_smoothContragredient_of_compact_cofinal`). Uniqueness of
   the socle of \(\tilde\rho\) gives
   \(\operatorname{im} r^\vee = \operatorname{im} j = \operatorname{im} q^\vee\).
4. **Equal kernels.** The private lemma `kernel_le_of_dual_range_le` shows:
   if \(a : \rho \to \pi_1\) and \(b : \rho \to \pi_2\) are intertwiners,
   \(\pi_1\) is smooth, and \(\operatorname{im} a^\vee \subseteq
   \operatorname{im} b^\vee\), then \(\ker b \subseteq \ker a\). Indeed, for
   \(v \in \ker b\) and a smooth functional \(\ell\) on \(\pi_1\), write
   \(a^\vee \ell = b^\vee m\). Then \(\ell(a v) = m(b v) = 0\), and smooth
   functionals separate the vectors of \(\pi_1\)
   (`eq_zero_of_smoothDual_annihilates`), so \(a v = 0\). Applying the lemma
   in both directions to \(q\) and \(r\) gives \(\ker r = \ker q\).

## The proof of `segmentHeadExistence`

1. **A representative and the dual factors.** Choose a representative
   \(A\) of the beginning of \(\Delta\). Let `B` be the block shape
   \((r, \dots, r)\) of \(mr\) given by the members (`cuspidalShape`). The
   factors are `segmentFactor Δ A i` \(= \nu^i A\), and their normalized
   product is `segmentInduced Δ A` by definition. Let
   \(D_i = \widetilde{\nu^i A}\) (`CuspidalProductContragredient.dualRep`),
   the smooth contragredient of the \(i\)-th factor.
2. **The dual data are distinct.** The cuspidal datum of \(D_i\) is the
   dual datum of the member \(\nu^i\rho\) (`dualRep_represents` and
   `segmentFactor_isRepresentedBy`). Dualizing cuspidal data is involutive
   (`dualDatum_dualDatum`), and the members of a segment are distinct
   (`segment_member_injective`). Hence the data of the \(D_i\) are pairwise
   distinct.
3. **The socle of the dual product.** `regularCuspidalProductSocle`, the
   proof of `RegularCuspidalProductSocleStatement`, applies to `B` and the
   factors \(D_i\). It gives an irreducible socle of
   \(D_0 \times D_1 \times \cdots \times D_{m-1}\).
   `nonempty_contragredient_cuspidalProductIso` identifies the smooth
   contragredient of `segmentInduced Δ A` with this product, so the same
   irreducible representation \(\pi_0\) is the irreducible socle of the
   smooth contragredient of `segmentInduced Δ A`.
4. **Hypotheses of the helper.** Compact open subgroups of
   \(\mathrm{GL}_{mr}(F)\) are cofinal
   (`Langlands.GeneralLinear.compactOpen_cofinal_allFieldBZ`). Every
   irreducible smooth representation of \(\mathrm{GL}_{mr}(F)\) with
   carrier in `Type (max uF uV)` is admissible
   (`CuspidalSupport.cuspidalEmbedding`). In particular \(\pi_0\) is
   admissible: it embeds into the smooth contragredient of the induction,
   so it is smooth (`isSmooth_of_injective`), and it is irreducible. The
   induction is admissible: the external tensor
   product of the admissible factors is admissible
   (`FiniteTensor.isAdmissible_external`), and normalized parabolic
   induction preserves admissibility
   (`Parabolic.normalizedInductionAdmissibility`).
5. **Conclusion.** `head_of_dual_socle` shows that the smooth
   contragredient \(\tilde\pi_0\) is the irreducible head of
   `segmentInduced Δ A`. Packaging \(\tilde\pi_0\) as a smooth
   representation (`isSmooth_smoothContragredient`) gives the required
   \(\pi\), witnessed by \(A\).

The theorem uses `set_option maxHeartbeats 2200000` and
`set_option backward.isDefEq.respectTransparency.types false`. Without
these two options, elaboration of the proof stops at a `whnf` heartbeat
timeout under the default limit.

## Dependencies

- `Langlands.AllFieldBZ.Classification.regularCuspidalProductSocle`: an
  ordered normalized product of supercuspidal factors with pairwise distinct
  cuspidal data has an irreducible socle with a unique image
  (Zelevinsky 1980, Proposition 2.10).
- `Langlands.AllFieldBZ.Classification.segment_member_injective`: the
  members of a segment are pairwise distinct.
- `Langlands.AllFieldBZ.Classification.CuspidalProductContragredient`:
  `dualRep`, `dualRep_represents`, `dualDatum_dualDatum` and
  `nonempty_contragredient_cuspidalProductIso`, the isomorphism
  \((A_1 \times \cdots \times A_k)^\sim \cong \tilde A_1 \times \cdots
  \times \tilde A_k\) for actual supercuspidal representatives.
- `Langlands.AllFieldBZ.Parabolic.normalizedInductionAdmissibility` and
  `Langlands.FiniteTensor.isAdmissible_external`: admissibility of the
  segment induction.
- `Langlands.AllFieldBZ.CuspidalSupport.cuspidalEmbedding`: irreducible
  smooth representations of \(\mathrm{GL}_n(F)\) are admissible, for
  carriers in an arbitrary universe.
- `Langlands.GeneralLinear.compactOpen_cofinal_allFieldBZ`: cofinality of
  compact open subgroups of \(\mathrm{GL}_n(F)\).
- Smooth duality, in `Langlands.Representation.Smooth.Contragredient` and
  `Langlands.Representation.Classification.SupercuspidalContragredientAux`:
  `smoothBidual_injective_of_compact_cofinal`,
  `smoothBidual_surjective_of_compact_cofinal`,
  `isAdmissible_smoothContragredient_of_compact_cofinal`,
  `contragredientMap_injective_of_surjective`,
  `contragredientMap_surjective_of_injective_of_compact_cofinal`,
  `isIrreducible_smoothContragredient_iff_of_bidual` and
  `eq_zero_of_smoothDual_annihilates`.
- `LocalFieldPackage.TopologicalData.segmentFactor`,
  `segmentFactor_isRepresentedBy`, `segmentInduced` and `IsSegmentHead`
  from `OrderedSegmentProducts`.

The theorem depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Relation to the literature

Zelevinsky, *Induced representations of reductive p-adic groups II. On
irreducible representations of GL(n)*, Ann. Sci. ENS (4) 13 (1980), §9.1,
printed p. 197 (`zelevinsky-1980-induced-ii`), describes
\(\langle\Delta\rangle^t\) as the unique irreducible quotient of
\(\rho \times \nu\rho \times \cdots \times \rho'\), with a reference to
Proposition 2.10, printed p. 180. The Lean proof does not use the
orientation graphs of §2. It obtains the unique quotient from the unique
socle of the dual product
\(\tilde\rho \times \widetilde{\nu\rho} \times \cdots \times \tilde\rho'\),
whose factors again have distinct cuspidal data. The comparison of
normalized induction with contragredients is Proposition 1.1(d), printed
p. 170. In §1.1, Zelevinsky fixes an arbitrary nonarchimedean local field
\(F\), with no restriction on its characteristic. Every result the Lean
proof uses is stated for such a field, given by the field package `F` with
its topological data `T`.
