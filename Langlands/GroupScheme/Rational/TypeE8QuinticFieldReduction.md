# Quintic cocycles of type `E_8` over a field: reduction to two cases

Module: `Langlands.GroupScheme.Rational.TypeE8QuinticFieldReduction`.

The module defines three properties of a field `F` and one proposition,
`TypeE8QuinticFieldReductionStatement`, which its theorem `typeE8QuinticFieldReduction`
proves. The proposition says that over a field of characteristic zero the vanishing of
quintic cocycles of quasi-split simply connected `E_8` follows from an isotropic case and an
anisotropic case, granted Platonov–Rapinchuk, Proposition 6.25, in the form
`TypeE8QuinticAnisotropicTorusCocycleStatement` (module
`Rational/TypeE8QuinticAnisotropicTorusStatement`). The two cases and Proposition 6.25 are
hypotheses here; they are not proved in this module.

## Notation

- `TitsIndexData G`, the numbering `e : d.Vertex ≃ Fin 8` with
  `d.cartan a b = CartanMatrix.E 8 (e a) (e b)`, `Cocycle`, `IsTrivial`, `IsMaximalTorus`,
  `IsAnisotropic` and `IsSplitTorus` are as in the Markdown page of
  `Rational/TypeE8QuinticAnisotropicTorusStatement`. `IsAnisotropic H` says that the split
  rank of `H` is zero; `¬ IsAnisotropic H` says that `H` is isotropic.
- `IsQuasiSplit G` (module `Reductive/QuasiSplit`) says that `G` is connected reductive and
  contains a Borel subgroup defined over the field. The Dynkin diagram of `E_8` has no
  nontrivial symmetry, so for these groups quasi-split is the same as split.
- `LocalGroupIso G H (GaloisCocycle.cover F L)` is a family of identifications of `G` and
  `H` over the cover `Spec L → Spec F`, and
  `φ.HasDiscrepancy (AutomorphicAction.conjugation (𝟙 G)) ξ` says that `H` is the twist of
  `G` by the cocycle `ξ` acting by inner automorphisms, with `φ` the identification over the
  cover. This notation is explained in the Markdown page of
  `Rational/IsotropicTwistSplitLineReduction`.

## The three field properties

All three quantify over a quasi-split simply connected absolutely almost-simple group `G`
of type `E_8` over `F` (affine and locally of finite type, with Tits index data `d` and a
numbering `e` by the `E_8` Cartan matrix) and a Galois extension `L/F` of degree `5`.

### `TypeE8QuinticCocycleVanishing F`

Every cocycle `ξ : Cocycle G (GaloisCocycle.cover F L)` is trivial, that is,
`H¹(L/F, G(L)) = 1`. This is the conclusion that Platonov–Rapinchuk establish for the
maximal solvable `{2,3}`-extension `E` of a totally complex number field in the final part
of Section 6.8 (printed pp. 393–396).

### `TypeE8QuinticIsotropicTwistVanishing F`

```lean
∀ (ξ : Cocycle G (GaloisCocycle.cover F L))
  (H : GroupScheme (Spec (CommRingCat.of F)))
  (φ : LocalGroupIso G H (GaloisCocycle.cover F L)),
  IsAffineHom H.X.hom → φ.HasDiscrepancy (AutomorphicAction.conjugation (𝟙 G)) ξ →
  ¬ IsAnisotropic H → ξ.IsTrivial
```

If the twist `H` of `G` by `ξ` is isotropic over `F`, then `ξ` is trivial. This is the
first case of the source's argument (printed p. 393): there it is settled by
Proposition 6.22 and the vanishing already established for groups of the other types.

### `TypeE8QuinticAnisotropicTwistTorus F`

With `ξ`, `H` and `φ` as above, if `H` is anisotropic over `F`, then there are a commutative
group scheme `T` over `F` and `j : T.toGrp ⟶ H` with `IsMaximalTorus j`,
`IsAnisotropic T.toGrp`, and `T` split over `L` (the base change of `T` along `F → L` is a
split torus). That is, the anisotropic twist `H` has a maximal `F`-torus which is
anisotropic over `F` and split over `L`.

This is the second case of the source's argument (printed pp. 393–394): by Theorem 6.30,
`H` has a proper semisimple `E`-subgroup isotropic over `L`; it is a group `SL_1(D)` for a
division algebra `D` of degree `5` containing `L`, whose norm torus `R^{(1)}_{L/E}(𝔾_m)`
is the first factor of an `L`-split maximal torus, completed by the same construction in
the semisimple part of its centralizer. In the source this torus is `E`-anisotropic
because `H` is.

## `TypeE8QuinticFieldReductionStatement`

```lean
def TypeE8QuinticFieldReductionStatement : Prop :=
  TypeE8QuinticAnisotropicTorusCocycleStatement.{u} →
    ∀ (F : Type u) [Field F] [CharZero F], TypeAFourCocycleVanishing F →
      TypeE8QuinticIsotropicTwistVanishing F → TypeE8QuinticAnisotropicTwistTorus F →
        TypeE8QuinticCocycleVanishing F
```

Assume Proposition 6.25 in the form `TypeE8QuinticAnisotropicTorusCocycleStatement`. Let
`F` be a field of characteristic zero over which simply connected groups of type `A_4` have
trivial cocycles (`TypeAFourCocycleVanishing F`) and which has the isotropic and the
anisotropic properties above. Then every cocycle of a quasi-split simply connected
absolutely almost-simple group of type `E_8` over `F` on a Galois cover of degree `5` is
trivial.

This is the structure of the source's proof that `H¹(L/E, G₀) = 1` (printed pp. 393–394),
with the field `E` replaced by any field of characteristic zero having the properties used.

## Proof

The theorem `typeE8QuinticFieldReduction` follows the source's case distinction.

1. `finiteGaloisTwistExistence` (module `Rational/FiniteGaloisTwistExistence`) gives a twist
   `H` of `G` by `ξ` acting by conjugation, with identification `E` over the cover
   `Spec L → Spec F` whose discrepancy is `ξ`.
2. If `H` is isotropic, the isotropic property gives the triviality of `ξ`.
3. If `H` is anisotropic, the invariants of `G` are transported to `H` along the
   isomorphism `E.toBaseChangeIso` of base changes to `L`: `H` is simply connected
   (`isSimplyConnectedFieldExtension` and `isSimplyConnected_fieldExtension_iff`) and
   absolutely almost simple (`IsAbsolutelyAlmostSimple.baseChange_of_algebraicExtension`
   and `IsAbsolutelyAlmostSimple.of_fieldExtension`); `titsIndexExistence` gives Tits index
   data `dH` for `H`, and `LocalGroupIso.exists_cartanEquiv_of_finiteGaloisCover` gives a
   bijection of simple roots preserving Cartan pairings, so `dH` is numbered by the `E_8`
   Cartan matrix. The anisotropic property gives a maximal torus `j : T ⟶ H`, anisotropic
   over `F` and split over `L`. Proposition 6.25, applied to `H`, `T` and `L`, shows that
   every cocycle of `T` on a finite Galois cover has trivial image in `H`. The
   prescribed-torus form of Platonov–Rapinchuk, Proposition 6.19,
   `LocalGroupIso.HasDiscrepancy.isTrivial_of_prescribedTwistTorus` (module
   `Rational/PureInnerTwistTorusReduction`), which needs `G` simply connected and
   quasi-split, `H` connected reductive and `F` infinite (true in characteristic zero),
   then gives the triviality of `ξ`.

## Source

Platonov–Rapinchuk, *Algebraic Groups and Number Theory*, Section 6.8, printed
pp. 393–394 (one-based PDF pp. 403–404): the paragraph beginning "We now proceed directly to
proving that `H¹(L/E, G₀)` is trivial", through the application of Proposition 6.19 and
Proposition 6.25.
