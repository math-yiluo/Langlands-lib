# Corollary II.2.6 of Kazhdan–Patterson from Theorem I.3.5, the global case and transport

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerExistenceReduction`
derives `KPExceptionalWhittakerExistenceStatement` (Corollary II.2.6 of D. A. Kazhdan and
S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.2, p. 127) from three
Library statements.

- `KPExceptionalWhittakerDimensionStatement` is their Theorem I.3.5, p. 79.
- `KPExceptionalWhittakerExistenceCompletionStatement` gives the corollary at the completions
  \(K_v\) of totally complex number fields \(K\) containing a primitive \(n\)-th root of unity,
  for the arithmetic Hilbert symbol of \(K_v\) or its inverse.
- `KPExceptionalWhittakerExistenceTransportStatement` says that the conclusion
  `KPExceptionalWhittakerExistenceAt F r n` passes along ring isomorphisms of nonarchimedean
  local fields that are continuous in both directions. The Library proves it
  (`kpExceptionalWhittakerExistenceTransport`), and the module also gives the deduction with
  that proof applied.

The module adds no definitions and no axioms.

## Realizing a local field with roots of unity as a completion

Let `F` be a nonarchimedean local field of characteristic zero and `n` positive with
`(primitiveRoots n F).Nonempty`. Then `exists_totallyComplex_completion_of_primitiveRoots` gives a
number field `K : Type u` that is totally complex and has a primitive `n`-th root of unity, a
finite place `v` of `K`, and a ring isomorphism
`(HeightOneSpectrum.adicAbv K v).Completion ≃+* F` continuous in both directions.

1. `Langlands.JacquetLanglands.exists_totallyComplex_completion` gives a totally complex number
   field `K₀`, a finite place `v₀` and a homeomorphic ring isomorphism
   `e₀ : v₀.adicCompletion K₀ ≃+* F`. The composite `j₀ : K₀ → F` of `e₀` with the
   inclusion of `K₀` in its completion has dense range, by
   `HeightOneSpectrum.denseRange_algebraMap` and the continuity and surjectivity of `e₀`.
2. Let `ζ` be a primitive `n`-th root of unity in `F`. Make `F` a `K₀`-algebra through `j₀`
   and let `K` be the intermediate field `K₀⟮ζ⟯ ⊆ F`. Since `ζ` is integral over `ℤ`, `K` is
   finite over `K₀`, hence a number field (`NumberField.of_module_finite`). It is totally complex
   because `K₀` is (`isTotallyComplex_of_algebra`), and `ζ ∈ K` is a primitive `n`-th root of
   unity of `K` (`IsPrimitiveRoot.coe_submonoidClass_iff`).
3. The inclusion `j : K → F` has dense range, because its range contains that of `j₀`.
4. Give `F` the normed field structure `LocalGalois.localNormedField F`. Its topology is the
   given one by definition, and it is complete and ultrametric. Then
   `Global.FieldRealization.exists_densePrime_completion j` yields the place
   `w = densePrime j` and a homeomorphic ring isomorphism `w.adicCompletion K ≃+* F`.
5. Compose with `finitePlaceCompletionRingEquiv w`, the identification of
   `(HeightOneSpectrum.adicAbv K w).Completion` with `w.adicCompletion K`. It is continuous in
   both directions by `finitePlaceCompletionContinuousMulEquiv`.

## Auxiliary results

- `kpExceptionalWhittakerExistenceAt_completion` deduces from
  `KPExceptionalWhittakerExistenceCompletionStatement` that the proposition
  `KPExceptionalWhittakerExistenceAt (HeightOneSpectrum.adicAbv K v).Completion r n` holds for
  every totally complex `K` with a primitive `n`-th root of unity, every finite place `v` and
  every `r`. The two propositions have the same binders. The hypotheses on roots of unity,
  `n ≠ 0` and the Hilbert symbol differ only in their proofs, which are equal by proof
  irrelevance, so the hypothesis applies directly.
- `residueNormalizedAbsoluteValue_natCast_eq_one_of_not_charZero` shows that if `F` does not have
  characteristic zero and `(n : F) ≠ 0`, then
  `LocalField.residueNormalizedAbsoluteValue F (n : F) = 1`. The characteristic is a prime
  `p` (`CharP.exists`, `CharP.char_is_prime_or_zero`). The image of `n` comes from the nonzero
  element `n` of `ZMod p`, so `(n : F) ^ (p - 1) = 1` by Fermat's little theorem
  (`ZMod.pow_card_sub_one_eq_one`). The absolute value of `n` is then a nonnegative real number
  whose `(p - 1)`-st power is `1`, so it is `1`.

## The deduction

`kpExceptionalWhittakerExistence_of_statements` proves `KPExceptionalWhittakerExistenceStatement`
(in universe `u`) from `KPExceptionalWhittakerDimensionStatement`,
`KPExceptionalWhittakerExistenceCompletionStatement` (both in universe `u`) and
`KPExceptionalWhittakerExistenceTransportStatement` (with both universes `u`). Fix `F`, `r` and
`n`. The goal is `KPExceptionalWhittakerExistenceAt F r n` by definition.

- If `F` has characteristic zero, take `hζ` and realize `F` as a completion `K_v` with
  `exists_totallyComplex_completion_of_primitiveRoots`.
  `kpExceptionalWhittakerExistenceAt_completion` gives the conclusion at `K_v`, and the
  transport statement moves it along the isomorphism to `F`.
- Otherwise `|n|_F = 1` by `residueNormalizedAbsoluteValue_natCast_eq_one_of_not_charZero`,
  and `kpExceptionalWhittakerExistence_of_dimensionStatement` (module
  `KPExceptionalWhittakerExistenceCases`) gives the conclusion from Theorem I.3.5.

This follows the paper's case division only in part. Kazhdan and Patterson use Theorem I.3.5
directly whenever the residue characteristic does not divide `n`, and the global argument
otherwise. Here every field of characteristic zero goes through the global statement, which
covers all residue characteristics.

`kpExceptionalWhittakerExistence_of_dimension_completion` discharges the transport hypothesis
of `kpExceptionalWhittakerExistence_of_statements` with the Library proof
`kpExceptionalWhittakerExistenceTransport` (module
`KPExceptionalWhittakerExistenceTransportProof`) at universes `u, u`. It proves
`KPExceptionalWhittakerExistenceStatement` from `KPExceptionalWhittakerDimensionStatement` and
`KPExceptionalWhittakerExistenceCompletionStatement` alone.

`kpExceptionalWhittakerExistence_of_completion` discharges the dimension hypothesis
of `kpExceptionalWhittakerExistence_of_dimension_completion` with the Library proof
`kpExceptionalWhittakerDimension` (module `KPExceptionalWhittakerDimensionProof`) at universe `u`.
It proves `KPExceptionalWhittakerExistenceStatement` from
`KPExceptionalWhittakerExistenceCompletionStatement` alone.
