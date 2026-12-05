# The Jacquet module of the opposite induction as a standard Levi Jacquet module

Module `Langlands.Covering.KazhdanPatterson.KPOppositeJacquetLeviTransport`.

Let `σ` be a central two-cocycle on `GL_r(F)` with values in `μ_n(F)` and `D` a local splitting,
so the cover carries `D.topology`. Let `I, J ⊆` the simple roots satisfy
`kpRootShape r I = (kpRootShape r J).reverse`, and let `w` be an element of the cover lifting the
block-reversal matrix of the shape `B = kpRootShape r J`. Then `x ↦ w x w⁻¹` maps the covered
Levi `M̃_I` onto `M̃_J`. The hypothesis `hc` records this membership relation for
`conjugationFunctor w⁻¹`, and `(ʷ⁻¹τ)(x) = τ(w x w⁻¹)`.

## Results

- **`kpParabolicInductionConjugationShapeIso`**: for a block shape `B'` with
  `kpRootShape r I = B'`, normalized induction of `ʷ⁻¹A` along the standard parabolic of `B'`,
  restricted to the whole covered Levi `M̃_univ`, is `i^G_I (ʷ⁻¹A)` in the standard Levi family
  (`kpLeviInduction`). *Proof.* Substitute `B' = kpRootShape r I`. Then the statement is
  `GroupTransport.inductionIsoApp` for the standard semidirect decompositions, as in
  `kpNormalizedInductionWholeLeviIso`.
- **`kpOppositeJacquetLeviIso`**: for a genuine representation `τ` of the covered Levi of `B`,
  ```
  r_B (ī_B τ) ≅ r^G_J (i^G_I (ʷ⁻¹τ)),
  ```
  where `ī_B = kpOppositeNormalizedInduction` is normalized induction from the opposite
  parabolic, `r_B = kpNormalizedJacquet`, and the right side is in the standard Levi family.
  *Proof.* Three isomorphisms are composed.
  1. `kpNormalizedJacquetWholeLeviIso` identifies `r_B` with `r^G_J`.
  2. The opposite induction is ordinary normalized induction along the opposite parabolic
     triple, because the opposite unipotent radical is unimodular (`trivialRadicalNormalizedInductionIso`,
     `kpOppositeParabolic_radical_isLimitOfCompactSubgroups`). Conjugation by `w⁻¹` carries the
     opposite parabolic of `B` to the standard parabolic of `B.reverse`
     (`inductionConjugationIsoApp` with `kpParabolic_reversal_conjugation`,
     `kpLevi_reversal_conjugation`, `kpRadical_reversal_conjugation`).
  3. `kpParabolicInductionConjugationShapeIso` passes to the standard Levi family.

## Sources

Conjugating the opposite parabolic of `B` to the standard parabolic of the reversed shape is
the standard reduction (Bernstein–Zelevinsky, Ann. Sci. ÉNS 10 (1977), §2; for covers,
Kaplan–Lapid–Zou, Represent. Theory 27 (2023), §5). The isomorphisms here are the Library's
transport isomorphisms composed.
