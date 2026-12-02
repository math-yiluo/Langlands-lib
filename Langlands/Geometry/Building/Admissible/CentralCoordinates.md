# Central coordinates of admissible building maps

The module uses `IsChartTorusMap.enlargedTranslation_snd` and
`centralFactorMap_smul` from `Admissible.IsomorphismProof`. The first identifies
the central-factor derivative with the map dual to restriction of rational
characters along the group homomorphism. It uses the torus square and
invariance of rational characters under inner automorphisms. The second uses
functoriality of the character valuation to show equivariance of
`centralFactorMap`. These identities lift a reduced admissible map to the
product with the induced central-factor map. In translated charts the central
coordinate is adjusted by the two chart representatives.

Axiom 4.1.4 supplies derived and central directions. Rational characters
vanish on the derived directions. The split component maps bijectively to the
central factor by real character evaluation and vanishes in the reduced
translation quotient. Together these identify the full cocharacter space with
the translation space of the enlarged apartment.

Two enlarged points over a common reduced apartment then differ by a full
cocharacter vector in that chart. `IsAdmissibleEnlargedMap.central_coordinate`
uses the central-coordinate identity to show that the central coordinate
of an admissible map differs from its induced linear map by a single constant.
When the source split component maps centrally, its vectors also have zero
reduced derivative in the target. `IsAdmissibleEnlargedMap.reduced` descends
the reduced coordinate to an admissible map, using injectivity of the target
chart to identify its reduced translation law. Precomposition by a central
translation preserves enlarged admissibility.

These are the coordinate arguments for Kaletha–Prasad, *Bruhat–Tits Theory:
A New Approach* (2023), §4.3.4 and §14.3, especially Proposition 14.3.1 and
Lemma 14.3.2, printed pp. 496–497. The rational-character normalization uses
Lemma 2.6.16. Registered source `kaletha-prasad-2023-bruhat-tits-new-approach`,
SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
