# Character localization of compact induction in groups with compact open subgroups

`Whittaker.compactLocalization_of_compactOpenSubgroups` proves, for an
abstract topological group, the character localization of compact
induction that `Langlands.Whittaker.compactLocalization` (module
`Langlands.Representation.Whittaker.CompactLocalizationProof`) and its
all-field port (module
`Langlands.AllField.Representation.Whittaker.CompactLocalizationProof`)
prove for the upper unipotent group of \(\mathrm{GL}_{n+1}\). The
argument is the same; only the facts about that unipotent group are
replaced by hypotheses on the group. This is an internal result: it
composes the Library results named below and adds no claim from the
literature.

## Statement

Let `G` be a topological group with `[IsTopologicalGroup G]`,
`[T2Space G]` and `[LocallyCompactSpace G]`, such that

- `hBasis`: every open set containing \(1\) contains a compact open
  subgroup;
- `hCover`: every element of `G` lies in a compact open subgroup.

For a closed subgroup `H` (`hH : IsClosed (H : Set G)`), a smooth
representation `σ : Representation ℂ H V` on an arbitrary complex
vector space and a smooth character `θ : Induction.SmoothCharacter ℂ G`,
the theorem gives a complex linear equivalence between

```
Jacquet.Localization.Coinvariants (Induction.compactInduced H σ)
  (⊤ : Subgroup G) (θ.toMonoidHom.comp (⊤ : Subgroup G).subtype)
```

and

```
Jacquet.Localization.Coinvariants σ (⊤ : Subgroup H)
  ((θ.toMonoidHom.comp H.subtype).comp (⊤ : Subgroup H).subtype),
```

that is, between the quotient of \(c\text{-}\mathrm{ind}_H^G\sigma\) by
the span of the \(\rho(g)f-\theta(g)f\) (\(g\in G\)) and the quotient of
\(\sigma\) by the span of the \(\sigma(h)v-\theta(h)v\) (\(h\in H\)).
The conclusion is `Nonempty` of the equivalence; no formula or
naturality is asserted.

## Proof

The private helpers are those of the unipotent-group proof:

- `coinvariantKer_top` and `characterRelations_top`: the
  \(\theta\)-relations for the full subgroup are the ordinary
  coinvariant relations of the twist of the representation by
  \(\theta^{-1}\) (via `Jacquet.Localization.relations_eq_twisted_ker`);
  `characterCoinvariantsEquiv` is the resulting identity on
  representatives;
- `coinvariantsEquiv`: ordinary coinvariants are transported along an
  equivalence of representations;
- `inverseSmoothCharacter`: the inverse of a smooth character is smooth;
- `compactLocalizationOfOrdinary`: given an equivalence between the
  ordinary coinvariants of \(c\text{-}\mathrm{ind}_H^G\) of the twist
  \(\tau=(\theta|_H)^{-1}\otimes\sigma\) and those of \(\tau\), the
  character quotients of the statement are equivalent, through
  `Induction.compactInductionTwistEquiv` for \(\theta^{-1}\).
- `compactLocalizationOfCompatible`: for regular right-invariant Haar
  measures on `G` and `H` and a compatible quotient measure on
  \(H\backslash G\) finite on compact sets, \(\tau\) is smooth
  (`isSmooth_twist_iff`) and `Induction.compactCoinvariantIntegralBijective`
  (module `Langlands.Representation.Induction.CompactCoinvariantBijectivityProof`),
  which uses `hBasis`, makes `Induction.compactCoinvariantDesc` a
  bijection, giving the ordinary equivalence.

The theorem itself installs Borel structures on `G`, `H` and the
quotient, takes Haar measures on `G` and on the locally compact closed
subgroup `H`, and obtains their right invariance from
`Haar.compactOpenCoverUnimodularity` (module
`Langlands.Analysis.Local.CompactOpenCoverUnimodularityProof`), which
uses `hCover`. `QuotientIntegration.compatibleMeasureExists` (module
`Langlands.Analysis.Local.QuotientMeasureExistence`) supplies a
compatible regular quotient measure, and
`compactLocalizationOfCompatible` concludes.
