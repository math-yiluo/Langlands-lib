# The cuspidal support of an automorphic representation of `GL_n`: proof

Module `Langlands.Global.Factors.CuspidalSupportDataProof` proves

```lean
theorem Langlands.Global.cuspidalSupportData :
    CuspidalSupportDataStatement.{u}
```

The target is the published proposition
`Langlands.Global.CuspidalSupportDataStatement` of module
`Langlands.Global.Factors.CuspidalSupportEveryPlaceStatement`, unchanged and
with its single universe parameter `u`.

[Target statement](CuspidalSupportEveryPlaceStatement.md)

## The statement

Let `F : Type u` be a number field with `CompactSpace (AdeleQuotient F)`,
let `r : ℕ`, and let `Q : IrreducibleOperatorSubquotient F r` be an
irreducible automorphic operator subquotient of `GL_(r+1)` over `F`. Then
there is exactly one `D : IsobaricData F` with `Q.HasCuspidalSupport.{u, u} D`.

Here `IsobaricData F` is `Multiset (PositiveRankCuspidalClass F)`.
`Q.HasCuspidalSupport D` says that there are cuspidal data
`(k, m, hm, T, P, h)` of total rank `r + 1` with these properties. The
presentations `P i` have factor universe `u`. `Q` is an induced constituent
of the data at every place (`IsInducedConstituent hm P h Q`: the finite
places, and every real and complex place). Finally,
`Finset.univ.val.map (fun i => ⟨m i, (T i).isoClass⟩) = D`.

## Proof

The Lean proof is one application:

```lean
cuspidalSupportDataReduction.{u} cuspidalSupportEveryPlace.{u}
  cuspidalSupportUniqueness.{u, u}
```

It combines three results of the Library.

1. `Langlands.Global.cuspidalSupportDataReduction`
   (`Langlands/Global/Factors/CuspidalSupportDataReductionProof.lean`) proves
   `CuspidalSupportDataReductionStatement.{u}`, the implication

   ```text
   CuspidalSupportEveryPlaceStatement.{u} →
     CuspidalSupportUniquenessStatement.{u, u} → CuspidalSupportDataStatement.{u}
   ```

   Existence: the cuspidal data supplied by the first premise witness the
   multiset of their classes. Uniqueness: the finite-place conjuncts of two
   witnesses give, by the second premise, a bijection of index sets matching
   the classes. So the two multisets of classes agree, by
   `Multiset.map_map` and `Multiset.map_univ_val_equiv`.
   [Reduction](CuspidalSupportDataReductionProof.md)
2. `Langlands.Global.cuspidalSupportEveryPlace`
   (`Langlands/Global/Factors/CuspidalSupportEveryPlaceProof.lean`) proves
   `CuspidalSupportEveryPlaceStatement.{u}`. Every irreducible automorphic
   operator subquotient `Q` is an induced constituent, at every place, of one
   tuple of actual cuspidal realizations with spectral presentations in
   universes `u, u`. This is the existence half of Getz–Hahn,
   Theorem 10.7.1, following Langlands (1979), Proposition 2 and Lemma 1.
   [Every-place cuspidal support](CuspidalSupportEveryPlaceProof.md)
3. `Langlands.Global.cuspidalSupportUniqueness`
   (`Langlands/Global/Factors/CuspidalSupportUniquenessProof.lean`) proves
   `CuspidalSupportUniquenessStatement.{u, uQ}` for all universes `u` and `uQ`.
   It is used here at `uQ := u`. If `Q` is a finite induced constituent of
   two families of cuspidal data, a bijection of the index sets matches their
   positive-rank cuspidal classes. This is Getz–Hahn, Corollary 10.7.3,
   derived from the rigidity of cuspidal inducing data (Jacquet–Shalika 1981,
   Theorem (4.4); Getz–Hahn, Theorem 10.7.2).
   [Uniqueness at the finite places](CuspidalSupportUniquenessProof.md)

With these universe instantiations, the two premises of the reduction are
exactly the types of `cuspidalSupportEveryPlace.{u}` and
`cuspidalSupportUniqueness.{u, u}`. Its conclusion is the target.

## Route and provenance

The proof follows the sentence of Getz–Hahn after Corollary 10.7.3: "Thus
every automorphic representation of `GL_n(𝔸_F)` is a subquotient of
`I(σ, λ)`, where `σ` and `λ` are unique up to a permutation in the sense made
precise in Theorem 10.7.2." Existence is Theorem 10.7.1 (Langlands), read at
every place through Langlands' Lemma 1 as described in the remark after the
theorem. Uniqueness up to a permutation is Corollary 10.7.3. The Library
absorbs the twists `λ_i` into the realizing cuspidal representations (see
the uniqueness proof page). Uniqueness up to a permutation of the classes is
then equality of the multisets of classes, which is how
`CuspidalSupportDataStatement` phrases it. The passage from one to the other
is the elementary multiset computation of the reduction, and is derived
content.

- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*,
  Graduate Texts in Mathematics 300, Springer (2024): (10.34), Theorem 10.7.1
  and the remark on Langlands' Lemma 1, printed pp. 286–287 (PDF pp. 298–299);
  Theorem 10.7.2, Corollary 10.7.3 and the sentence after it, printed p. 287
  (PDF p. 299). Registered source
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`. The
  registered October 2026 errata `getz-hahn-2024-errata-2026-10` (SHA-256
  `e641ec2a5485443f792935afe5ae4940323755968f784ce290a96d9cd76fc1c2`) have no
  Chapter 10 entry.
- R. P. Langlands, *On the notion of an automorphic representation. A
  supplement to the preceding paper*, in *Automorphic Forms, Representations
  and L-Functions* (Corvallis), Part I, Proc. Sympos. Pure Math. **33**
  (1979): Lemma 1 and its proof, printed p. 203 (PDF p. 198);
  Proposition 2, printed p. 204 (PDF p. 199). Registered source
  `langlands-1979-notion-automorphic-representation`, SHA-256
  `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`; the
  printed page is the PDF page plus 5.

The proofs of the three inputs, with their own sources, are described on
their pages linked above.

## Use

The theorem defines the cuspidal-support map from irreducible automorphic
operator subquotients of `GL_(r+1)` to `IsobaricData F`. Combined with
`CuspidalIsobaricSupportStatement` (same statement module), it shows that
the summands of an isobaric representation are determined up to
permutation. Suppose `Q` is the isobaric sum of cuspidal realizations
`T i` whose presentations have factor universe `u`. Then the multiset of the
classes of the `T i` is the only cuspidal support of `Q`. This consequence
is not stated in Lean here. See §4 of the statement Markdown.

## Checks

The module compiles with no errors and no warnings. The theorem has the
single universe parameter `u`. It depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`.
