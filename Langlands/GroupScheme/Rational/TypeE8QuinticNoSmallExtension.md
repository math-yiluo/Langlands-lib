# Quintic cocycles of type `E_8` over a field without extensions of degree at most four

Module: `Langlands.GroupScheme.Rational.TypeE8QuinticNoSmallExtension`
(namespace `Langlands.GroupScheme`).

The module states `TypeE8QuinticNoSmallExtensionStatement` and proves it
(`typeE8QuinticNoSmallExtension`). It also proves
`HasNoExtensionOfDegreeAtMostFour.exists_pow_eq` and
`typeE8QuinticAnisotropicTwistTorus_of_hasNoExtensionOfDegreeAtMostFour`.

## Notation

- `HasNoExtensionOfDegreeAtMostFour F` (module
  `Langlands.GroupScheme.Rational.SmallAnisotropicInnerTypeA`) says that every finite field
  extension of `F` of degree at most `4` has degree `1`.
- `TypeAFourCocycleVanishing F` (module
  `Langlands.GroupScheme.Rational.TypeE8QuinticAnisotropicTorusStatement`) says that every
  simply connected absolutely almost-simple group over `F` whose absolute simple roots are
  numbered by the Cartan matrix `A_4` has trivial cocycles on every finite Galois field
  cover `Spec M → Spec F`.
- The three properties of the module
  `Langlands.GroupScheme.Rational.TypeE8QuinticFieldReduction` concern a quasi-split simply
  connected absolutely almost-simple group `G` of type `E_8` over `F` (affine and locally of
  finite type, with Tits index data whose Cartan matrix is `CartanMatrix.E 8` in a numbering
  of the absolute simple roots), a Galois extension `L/F` of degree `5`, a cocycle `ξ` of
  `G` on the cover `Spec L → Spec F`, and an affine group `H` over `F` which is the twist of
  `G` by `ξ` acting by conjugation (a `LocalGroupIso G H` over the cover whose discrepancy
  is `ξ` through `AutomorphicAction.conjugation (𝟙 G)`):
  - `TypeE8QuinticCocycleVanishing F`: every such `ξ` is trivial;
  - `TypeE8QuinticIsotropicTwistVanishing F`: if `H` is not anisotropic, then `ξ` is
    trivial;
  - `TypeE8QuinticAnisotropicTwistTorus F`: if `H` is anisotropic, then `H` has a maximal
    torus which is anisotropic over `F` and whose base change to `L` is a split torus.

## The statement

```lean
def TypeE8QuinticNoSmallExtensionStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F], HasNoExtensionOfDegreeAtMostFour F →
    TypeAFourCocycleVanishing F → TypeE8QuinticIsotropicTwistVanishing F →
      TypeE8QuinticCocycleVanishing F
```

Let `F` be a field of characteristic zero such that every finite field extension of `F` of
degree at most `4` has degree `1`. Suppose that simply connected groups of type `A_4` over
`F` have trivial cocycles on finite Galois field covers, and that a cocycle of a quasi-split
simply connected group of type `E_8` over `F` on a Galois cover of degree `5` is trivial
whenever the corresponding twist is isotropic. Then every cocycle of a quasi-split simply
connected group of type `E_8` over `F` on a Galois cover of degree `5` is trivial.

The statement does not prove its two hypotheses on cocycles: the vanishing for type `A_4`
and the vanishing in the isotropic case are assumptions.

## Mathematical origin

The statement is an auxiliary result of the formalization, not stated in a source in this
form. It is the anisotropic case of the proof of Theorem 6.29 for `p = 5` in Section 6.8 of
Platonov–Rapinchuk, *Algebraic Groups and Number Theory* (printed pp. 393–394; the theorem
is due to Chernousov). There `E` is the maximal solvable extension of a totally complex
number field whose degree involves only the primes `2` and `3`, `L/E` is a cyclic extension
of degree `5`, and `G` is a form of `E_8` over `E` split by `L`. If `G` is isotropic over
`E`, the book reduces to a proper subgroup. If `G` is anisotropic over `E`, the book
constructs a maximal `E`-torus of `G` which is anisotropic and split by `L`, using
Theorem 6.30 and the fact that `E` has no extensions of degree at most `4`, and concludes
by Proposition 6.19 and Proposition 6.25, which uses the triviality of cocycles of groups
of type `A_4` over `E`.

The statement keeps the anisotropic case and replaces `E` by an arbitrary field of
characteristic zero without extensions of degree `2`, `3` or `4`; the two facts about `E`
used besides this property, the vanishing for type `A_4` and the isotropic case, are kept
as hypotheses.

## Proof

1. *Square roots and cube roots* (`HasNoExtensionOfDegreeAtMostFour.exists_pow_eq`). Let
   `n` be `2` or `3` and `a ∈ F`. If `X^n − a` had no root in `F`, it would be irreducible,
   a polynomial of degree `2` or `3` without a root being irreducible
   (`Polynomial.irreducible_of_degree_le_three_of_not_isRoot`). Then
   `AdjoinRoot (X^n − a)` would be a field extension of `F` of degree `n ≤ 4` and
   `n ≠ 1`, contradicting the hypothesis on `F`. So every element of `F` is a square and a
   cube.

2. *The torus in an anisotropic twist*
   (`typeE8QuinticAnisotropicTwistTorus_of_hasNoExtensionOfDegreeAtMostFour`:
   `TypeE8QuinticAnisotropicTwistTorus F`). A field of characteristic zero is infinite. The
   theorem `typeE8QuinticTwistMaximalTorusReduction` of the module
   `Langlands.GroupScheme.Rational.TypeE8QuinticAnisotropicTwistReduction` gives, for an
   anisotropic group `H` over `F` isomorphic over `L` to the quasi-split group `G`, a
   maximal torus of `H` anisotropic over `F` and split over `L`, provided that every
   element of `F` is a square and a cube and that two results on finite homomorphisms from
   the norm-one torus of `L/F` hold over `F`. The squares and cubes are step 1. The first
   result, for anisotropic absolutely almost simple groups of Lie dimension at most `25`
   which are isotropic over `L`, is `smallLieDimensionNormOneMap` (module
   `Langlands.GroupScheme.Rational.SmallLieDimensionNormOneMap`); the second, for
   nontrivial anisotropic simply connected groups split over `L` of split rank at most `4`,
   is `smallSplitRankNormOneMap` (module
   `Langlands.GroupScheme.Rational.SmallSplitRankNormOneMap`). Both hold over an infinite
   field without extensions of degree at most `4`. The isomorphism over `L` between `G`
   and the twist `H` is the one underlying the `LocalGroupIso` (`toBaseChangeIso`).

3. *Conclusion* (`typeE8QuinticNoSmallExtension`). The theorem
   `typeE8QuinticCocycleVanishing_of_twistCases` of the module
   `Langlands.GroupScheme.Rational.TypeE8QuinticTwistTorusVanishing` derives
   `TypeE8QuinticCocycleVanishing F` from `TypeAFourCocycleVanishing F`,
   `TypeE8QuinticIsotropicTwistVanishing F` and `TypeE8QuinticAnisotropicTwistTorus F` over
   a field of characteristic zero: a twist of `G` by `ξ` exists, it is isotropic or
   anisotropic, and in the anisotropic case the torus of step 2 makes `ξ` trivial. The
   third input is step 2.
