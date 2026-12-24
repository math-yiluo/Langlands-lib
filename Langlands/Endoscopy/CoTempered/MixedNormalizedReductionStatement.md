# Reduction of the normalized side of the mixed comparison to its inputs

`MixedNormalizedReductionStatement` (universes `u t l`) is the implication

    MixedPairArthurStatement → MixedMiddleHolomorphyStatement →
      MixedMiddleStructureStatement → MixedPairRenormalizationStatement →
      MixedNormalizedSingleStatement → MixedNormalizedStatement,

all at the same universes. The conclusion `MixedNormalizedStatement` and the last hypothesis
`MixedNormalizedSingleStatement` are stated in `Langlands.Endoscopy.CoTempered.MixedNormalized`;
the four other hypotheses are stated in `Langlands.Endoscopy.CoTempered.MixedPairInputs`, whose
Markdown explains their sources and formulation. This module states the implication and does
not prove it.

## Origin

The statement is an internal reduction following the proof of the inductive step of AGIKMS
Proposition 4.5.2 (Atobe, Gan, Ichino, Kaletha, Mínguez, Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv 2410.13504v3, §4.5, printed pp. 94–96).
There `ψ'` is the parameter obtained from `ψ` by removing the mixed block `ψ₀ = φ₀ ⊠ S₂`,
and the action on the middle term `π_{ψ̂'} × Î_{ψ₀}` of the nonsplit extension of `π_{ψ̂}`
by the product `π_{ψ̂'} × π_{ψ₀ᴬ}` (the representation `sub`, identified with
`hat × low` by `ι`) is the twisted normalized operator
`R̃_P(θ ∘ w, ·)` built with the normalization of `π_{ψ̂'} × π_{ψ̂₀}`, and AGIKMS compute what
it induces on the submodule and on the quotient. In the notation of `MixedNormalizedStatement`
(`hat`, `low`, `base`, `Î₀`, `j₀`, `ι`, `ext`) the hypotheses supply the steps of that
computation:

- `MixedMiddleStructureStatement`: an Arthur row `tgt₀` of the one-block family
  `swapRep (X k)` (the representation `π_{ψ̂₀}`) and a nonsplit extension
  `low → Î₀ → tgt₀` whose inclusion is `j₀`;
- `MixedNormalizedSingleStatement`, applied to the one-block family of `X k` and this
  extension: a `θ`-twisted automorphism `β` of `Î₀` inducing Arthur's actions of `low` and
  `tgt₀`;
- `MixedMiddleHolomorphyStatement`: the twisted operator on `hat × Î₀` with block actions
  `hat.action` and `β`, normalized by the pair factors of `(hat, tgt₀)`, has a value at
  `(0, 0)` (Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, I.6.3 Lemma (ii), with AGIKMS
  Lemma 1.7.3);
- `MixedPairArthurStatement` (AGIKMS Theorem 1.9.1 for two blocks): the twisted normalized
  operators on `hat × tgt₀` and on `hat × low` are Arthur's actions of `tgt` and `sub`;
- `MixedPairRenormalizationStatement`: on `hat × low`, the operator normalized by
  `(hat, tgt₀)` is `c₀` times the one normalized by `(hat, low)`, `c₀` the value at `0` of
  the ratio of the normalizers `MixedSign.normalizer` of `diagonalA (X k)` and of
  `swapRep (X k)`.

The comparison of the operator on `hat × Î₀` with those on `hat × low` and `hat × tgt₀`
along `pairMap j₀` and `pairMap q₀` (`q₀` the quotient map of the extension
`low → Î₀ → tgt₀`) is the naturality of the twisted normalized operators,
`MixedPairNaturalityStatement` of `MixedPairInputs`. The Library proves it
(`mixedPairNaturality`, module `Langlands.Endoscopy.CoTempered.MixedPairNaturalityProof`),
so it is not a hypothesis here. Exactness of `pairMap` identifies `tgt` with `hat × tgt₀`
compatibly with the quotient maps. The operator on `hat × Î₀` then induces Arthur's action of
`tgt` on the quotient and `c₀` times Arthur's action of `sub` on the submodule, and these two
identities give the normalized families of `MixedOperators.Normalized` with the normalizers
`a`, `b` of `MixedNormalizedStatement`.
