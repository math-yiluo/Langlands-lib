# The image of a nonzero map `I(δ, s) → I(wδ, ws)` is the irreducible head

Module `Langlands.Representation.NormalizedIntertwining.QuotientImageCore`.

## Declarations

- `QuotientImage.nonempty_standardModule_iso_upper` identifies the standard module of Langlands data
  `t` in tempered form with `upper T t.shape (twistedTensor T t)`. Both are the normalized
  induction of the tensor product of the twisted blocks.
- `QuotientImage.hasIrreducibleHead_induced` shows that if `I(δ, s)` (the induced representation of
  `squareIntegrableDatum`) is isomorphic to the standard module of `t`, it has an
  irreducible head (`glRegularLanglandsHeadExistence`, `IsIrreducibleHead.of_equiv`).
- `QuotientImage.exists_upper_opposite` applies to `0 < N` and blocks with
  `IsUnitarySquareIntegrableBlocks` and `Re(s_1) ≥ ⋯ ≥ Re(s_r)`. There are Langlands data
  `t` in tempered form with `I(δ, s) ≅ upper T t.shape (twistedTensor T t)` and
  `I(wδ, ws) ≅ opposite T t.shape (twistedTensor T t)`, and `I(δ, s)` has an irreducible
  head. The data `t` come from `squareIntegrableEqualExponentGrouping`. For the opposite
  induction, `nonempty_reversed_iso_opposite` uses grouped factors matched to the unitary
  parts by `rankIso_of_heq`.
- `QuotientImage.isIrreducibleHead_range` shows that for `0 < N` and the same hypotheses, the image
  of every nonzero intertwiner `A : I(δ, s) → I(wδ, ws)` is an irreducible head of
  `I(δ, s)` (`IsIrreducibleHead`). The proof combines `exists_upper_opposite`,
  `TemperedOppositeImage.isIrreducible_image` and
  `Classification.isIrreducibleHead_range_of_iso`.

## Provenance

Mœglin–Waldspurger (1989), §I.2 (1), states that the Langlands quotient is the
unique irreducible quotient of `I(δ, s)` and the image of `N(w, δ, s)`. The results here
identify the image of every nonzero intertwiner `I(δ, s) → I(wδ, ws)` with the irreducible head.
