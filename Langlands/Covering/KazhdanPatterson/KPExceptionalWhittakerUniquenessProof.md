# Kazhdan–Patterson, Corollary I.3.6

`kpExceptionalWhittakerUniqueness` proves `KPExceptionalWhittakerUniquenessStatement`, the
statement of Corollary I.3.6 in
`Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerUniquenessStatement`. Let `F` be a
nonarchimedean local field containing a primitive `n`-th root of unity, with `|n|_F = 1` (written
`LocalField.residueNormalizedAbsoluteValue F (n : F) = 1`; the residue characteristic does not
divide `n`). For `0 < r`, the space of Whittaker functionals on the exceptional representation of
the parameter-`c` `n`-fold cover of `GL_{r+1}(F)`, built from the Hilbert symbol or its
inverse, has rank `1` exactly when `r + 2 = n` and
`(n : ℤ) ∣ 2 * (c + 1)`, or `r + 1 = n`. The hypothesis `|n|_F = 1` is that of Theorem I.3.5,
and the proof uses it through that theorem.

The proof has two steps.

`kpExceptionalWhittakerUniqueness_of_dimension` derives the uniqueness
criterion from the dimension statement of Theorem I.3.5. At each cover over a
field `F` as above (primitive `n`-th root of unity, `|n|_F = 1`), the
dimension statement identifies the cardinal rank of the Whittaker space with
the natural number `kpFreeDotOrbitImageCount (r + 1) n c`; the proof passes it
the field, root-of-unity and `|n|_F = 1` hypotheses of the target. Injectivity of the
natural-number cast into cardinals reduces rank one to the assertion that
this count is one. The hypothesis \(0<r\) gives matrix size \(r+1\ge 2\).
In this size `kpFreeDotOrbitImageCount_eq_one_iff` from
`Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerOrbitCount` yields exactly the two
alternatives in `KPExceptionalWhittakerUniquenessStatement`.

`kpExceptionalWhittakerUniqueness` applies this deduction to
`kpExceptionalWhittakerDimension`, the proof of `KPExceptionalWhittakerDimensionStatement`
(Theorem I.3.5) in `Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerDimensionProof`.

Theorem I.3.5 and Corollary I.3.6 occur in §I.3, printed p. 79 (PDF p. 46), where the corollary
is left to the reader as a combinatorial exercise.
[Kazhdan and Patterson, *Metaplectic forms*](https://doi.org/10.1007/BF02698770)
