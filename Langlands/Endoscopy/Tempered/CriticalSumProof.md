# From the global pairs to the summed comparison

`Langlands.Endoscopy.Tempered.criticalSum` proves
[`CriticalSumStatement`](CriticalSumStatement.md). It applies the global results
`arthurSummed` ([`ArthurSummedStatement`](ArthurSummedStatement.md)) and
`mokSummed` ([`MokSummedStatement`](MokSummedStatement.md)) at the universes of
the simultaneous comparison, and uses `pureLocalization`
([`PureLocalizationStatement`](PureLocalizationStatement.md)) and `mokSigns`
([`MokSignsStatement`](MokSignsStatement.md)) to localize `D.comparison` at
the relevant set of global components. The proof does not construct the global
pairs: they, their genericity and the coordinate identifications are hypotheses
of the statement.

## The common final step

The private lemma `apply_pure` contains the step shared by all branches. Suppose
that

* `C` is the component data of a generic global pair, with `C.SummedOn T` for a
  finite set `T` of its components;
* `PureAt` holds for `C` and a map `ρ` on raw sign vectors;
* `α : A.S ≃ C.S` satisfies `α (A.project a) = ρ a` for every raw vector `a`;
* a component `p` lies in the summation range `InSum A cse` exactly when
  `α p ∈ T`.

The index map `index` supplied by `PureAt` agrees with `ρ` on every raw vector
projecting to the given index. Lifting each index along the surjection
`A.onto` then shows `index i = α i.val` for every index `i`. The two ordered product
formulas of `PureAt` thus hold with the component map `fun i => α i.val`, and
`pureLocalization` gives a localization `L : C.Localization T D.comparison`. The
last component of `C.SummedOn T`, applied to `L` and the genericity of `C`,
gives `D.comparison.Summed`.

In the exceptional regimes `InSum` holds for every component, so with
`T = Finset.univ` the range condition is automatic (`full_range`).

## Arthur's pairs

`ArthurTerms` supplies a surjective homomorphism `ρ` from the raw bits onto
the components, written additively, whose kernel consists of the scalar sign
relations. By `A.zero` this is also the kernel of `A.project`. Applying it to
differences gives `ρ a = ρ b ↔ A.project a = A.project b`. Choose a section
`σ` of `A.project` and set `f p = ρ (σ p)`. Then
`f (A.project a) = ρ a` for every raw vector `a`. This shows that `f` is injective, and surjectivity of `ρ` gives surjectivity of `f`. Hence
`f` is a bijection `α : A.S ≃ C.S` compatible with every lift.

* Regular regime, `T = C.ell`. If `p = A.project a`, where `a` has bit one at
  every double plane, then `α p = ρ a` is elliptic by the determinant
  criterion of `ArthurTerms`. Conversely, if `α p` is elliptic, lift `p` to a raw
  vector `a`. The same criterion shows that `a` has bit one at every double
  plane, so `p` lies in the range. This uses `SummedOn P.C P.C.ell` from
  `arthurSummed` for an `EllipticPair`, and the first component of its
  conclusion for a `DoubledPair` (the main pair; the companion enters only
  through `arthurSummed`).
* Exceptional regimes, `T = Finset.univ`: the `ExceptionalPair` conclusion of
  `arthurSummed` and the explicit `Generic` hypothesis of `ArthurCase`.

## Mok's pairs

`MokTerms` supplies labels satisfying `MokLabels`. The map `ρ` sends a raw vector to
the image under the localization `loc` of the pair of its determinant signs
modulo the central sign.

* Regular regime (`mok_regular`). The second part of `mokSigns`, with the
  enumeration of doubled constituents in `MokRegular`, gives
  `α : A.S ≃ Case1 q r` with `α (A.project a)` equal to the class of the
  determinant signs of `a`, and with `InSum A .regular p ↔ α p ∈ ell1 q r`.
  Compose with `loc`. The equality `ell_eq` of the pair,
  `C.ell = (ell1 q r).map loc`, turns the range condition into membership in
  `C.ell`. The proof uses the first component of the conclusion of `mokSummed`,
  `SummedOn C C.ell`, both for `EllipticPair q r` and for `DoubledPair`.
* Exceptional regimes (`mok_full`). The first part of `mokSigns` gives the
  identification `α : A.S ≃ Components odd` compatible with lifts. Compose with
  `loc`, take `T = Finset.univ`, and use the `SummedOn` component of the
  `ExceptionalPair` conclusion for `odd2 r` and `odd3 r` respectively.

In each branch the genericity of the pair is the field `generic` of the pair
structure, except in Arthur's exceptional branch, where it is the hypothesis
`P.C.Generic` of `ArthurCase`.
