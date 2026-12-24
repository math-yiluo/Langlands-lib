# A representative global gerbe and localizing maps

T. Kaletha, *Global rigid inner forms* (2018), §3.6, uses a profinite
extension representing the class of §3.5. Here the construction of the
global class **assumes** `CanonicalClassStatement`, the existence and
uniqueness assertion of Proposition 3.5.2.

For fixed lifts and an admissible tower $S$, `canonicalClass` chooses
the unique class satisfying the finite and adelic conditions.
`canonicalClass_eq_iff` tests equality with this class by checking the
two conditions on any exhaustive tower. Indeed `AdelicTower` permits
changing back to $S$ before applying uniqueness. The extension
`canonicalGerbe` is `BandH2.extension` of this class and represents it
by `BandH2.represents`. Equality of classes for two admissible towers
therefore gives equality of these chosen extensions. This assertion is
about a fixed choice function on classes.

At every completion `canonicalLocals` chooses a canonical extension for
the place invariant using `canonicalExtensionExistence`. This choice is
independent of the global existence hypothesis. Given any class satisfying
the two global conditions and an extension representing it,
`BandH2.IsCanonical.localizingMap` supplies a map from any canonical local
extension to this global extension. It uses the adelic comparison in
`LocalCanonical` and the local theorem `canonicalExtensionUniqueness` to
transport the comparison to the specified local representative. The map
induces the localization of bands and the decomposition homomorphism of
Galois groups.

`canonicalLocalizingMap` specializes these choices to the selected
extensions. Applying this construction with `admissibleEmbeddings` and
`admissibleTower` gives `exists_canonicalGerbe` for every number field,
still under `CanonicalClassStatement`. The construction makes no claim
that the maps themselves are unique.
