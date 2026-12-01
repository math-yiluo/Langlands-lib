# Uniqueness of the cuspidal support at the finite places: proof

`Langlands.Global.cuspidalSupportUniqueness` proves
`Langlands.Global.CuspidalSupportUniquenessStatement.{u, uQ}`, unchanged, with
all of its hypotheses and both universe parameters: `u` for the number field and
the local constituents, and `uQ` for the factor universe of the spectral
presentations.

[Target statement](CuspidalSupportStatement.md)

The statement is Getz–Hahn, Corollary 10.7.3, read at the finite places. Let `F`
be a number field and `Q` an irreducible automorphic operator subquotient of
`GL_(r+1)` over `F`. Suppose `Q` is a finite induced constituent
(`IsFiniteInducedConstituent`) of cuspidal data `(m i, T i, P i, h i)`
(`i < k`) and also of cuspidal data `(m' j, T' j, P' j, h' j)` (`j < k'`), with
`∑ (m i + 1) = r + 1 = ∑ (m' j + 1)`. Then a bijection `e : Fin k ≃ Fin k'`
matches the full positive-rank cuspidal classes:
`⟨m i, (T i).isoClass⟩ = ⟨m' (e i), (T' (e i)).isoClass⟩` for every `i`.

## Proof

The Lean proof is one application:

```lean
cuspidalSupportUniqueness_of_rigidity.{u, uQ} cuspidalInducingDataRigidity.{u, uQ}
```

It combines two results of the Library.

1. `Langlands.Global.cuspidalSupportUniqueness_of_rigidity`
   (`Langlands/Global/Factors/CuspidalSupportUniquenessReduction.lean`)
   proves `CuspidalSupportUniquenessReductionStatement.{u, uQ}`, the implication
   `CuspidalInducingDataRigidityStatement.{u, uQ} →
   CuspidalSupportUniquenessStatement.{u, uQ}`. Let `(A, S)` witness the first
   constituent predicate and `A'` the second. At each finite place `v`, both
   `A v` and `A' v` are irreducible and inject into the local restriction of `Q`.
   The sum of the images of the intertwiners from `A' v` into that restriction
   is nonzero and stable under the local group and under its centralizer;
   `OperatorSubquotient.isJointlyIrreducible_localCentralizerOperators` then
   makes it the whole restriction, and
   `CompactSplitting.isotypicPart_comap_of_injective` with
   `CompactSplitting.nonempty_equiv_of_isotypicPart_eq_top` gives
   `A' v ≅ A v`. Take the finite set formed by `S` and the tensor-exceptional
   sets of all the presentations `P i` and `P' j`. At a place outside it, the
   reference vectors give nonzero integral fixed vectors in every inducing
   component, so `LocalRealization.padicClass_isSpherical_iff` makes every
   `localClass (P i) (h i) v` and `localClass (P' j) (h' j) v` spherical. There
   `A v` has a nonzero spherical fixed vector and is a subquotient of the first
   normalized induction, and `Unramified.isSubquotientOf_iff_of_equiv` carries the
   second subquotient relation along `A' v ≅ A v`. So `A v` is a common spherical
   subquotient of both normalized inductions at every place outside the finite
   set, which is the hypothesis of `CuspidalInducingDataRigidityStatement`; its
   conclusion is the required bijection.
   [Reduction](CuspidalSupportUniquenessReduction.md)
2. `Langlands.Global.cuspidalInducingDataRigidity`
   (`Langlands/Global/Factors/CuspidalInducingDataRigidityProof.lean`) proves
   `CuspidalInducingDataRigidityStatement.{u, uQ}`, the finite-place form of
   Jacquet–Shalika II, Theorem (4.4) (Getz–Hahn, Theorem 10.7.2). Its proof
   passes from the common spherical subquotients to equal Euler polynomials of
   the summed spectral systems at almost all places, and recovers the two lists
   of cuspidal classes, with multiplicities, from the linear independence of the
   power traces of distinct cuspidal classes (Jacquet–Shalika II,
   Theorem (4.2)).
   [Rigidity of cuspidal inducing data](CuspidalInducingDataRigidityProof.md)

Both results are instantiated at the target's universes `u` and `uQ`. The
premise of the reduction is then exactly the proved rigidity statement, and the
conclusion is the target.

## Route and provenance

The proof follows Getz–Hahn's derivation of Corollary 10.7.3 from Theorem 10.7.2,
which they state "immediately implies" the corollary: an irreducible subquotient
of both induced representations has, at almost all places, an irreducible
unramified local component that is a subquotient of both local inductions, and
Theorem 10.7.2 then matches the cuspidal data up to a permutation. The Library
reads the cuspidal data with the determinant twists `|det|^(λ_i)` absorbed into
the realizing cuspidal representations, as in Getz–Hahn's remark
`π_i = |det|^(λ_i) π_i^1` (p. 288), so the matching of the `σ_i` and `λ_i` in
Getz–Hahn becomes the equality of full positive-rank cuspidal classes. The
identification of the two local constituents at a place uses that the local
restriction of `Q` has a single irreducible type, the isotypy that Flath derives
at the end of the proof of his Theorem 1; here it is obtained directly from the
two embeddings supplied by the hypotheses.

- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*,
  Graduate Texts in Mathematics 300, Springer (2024): Theorem 10.7.2,
  Corollary 10.7.3 and the sentence after it, printed p. 287 (PDF p. 299);
  `π_i = |det|^(λ_i) π_i^1`, printed p. 288 (PDF p. 300). Registered source
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
- H. Jacquet and J. Shalika, *On Euler Products and the Classification of
  Automorphic Forms II*, Amer. J. Math. **103** (1981), 777–815: Theorem (4.4),
  printed p. 809 (PDF p. 34); the definition of associate pairs, printed p. 808
  (PDF p. 33). Registered source `jacquet-shalika-1981-euler-ii`, SHA-256
  `4d3f68841a558631a1624482d497665c2b52059bb9e0b7333948b8d1610b57d8`; the printed
  page is the PDF page plus 775.
- D. Flath, *Decomposition of representations into tensor products*, in
  *Automorphic Forms, Representations and L-Functions* (Corvallis), Part I,
  Proc. Sympos. Pure Math. **33** (1979): end of the proof of Theorem 1, printed
  p. 180 (PDF p. 176). Registered source `flath-1979-tensor-products`, SHA-256
  `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`; the printed
  page is the PDF page plus 4.

## Checks

The module compiles with no errors and no warnings. The theorem has universe
parameters `u` and `uQ`. It depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`.
