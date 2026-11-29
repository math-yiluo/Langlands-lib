# Quintic cocycles of type `E_8` whose twist has a quintic-split anisotropic torus

Module: `Langlands.GroupScheme.Rational.TypeE8QuinticTwistTorusVanishing`.

The module states `TypeE8QuinticTwistTorusVanishingStatement` and proves it
(`typeE8QuinticTwistTorusVanishing`). It also proves
`typeE8QuinticCocycleVanishing_of_twistCases`.

## Notation

- `TitsIndexData G`, the numbering `e : d.Vertex ≃ Fin 8` with
  `d.cartan a b = CartanMatrix.E 8 (e a) (e b)`, `Cocycle`, `IsTrivial`, `IsMaximalTorus`,
  `IsAnisotropic`, `IsSplitTorus` and `TypeAFourCocycleVanishing F` are as in the Markdown
  page of `Rational/TypeE8QuinticAnisotropicTorusStatement`. `TypeAFourCocycleVanishing F`
  says that every simply connected absolutely almost-simple group of type `A_4` over `F` has
  trivial cocycles on every finite Galois field cover of `Spec F`.
- `IsQuasiSplit G`, `LocalGroupIso G H (GaloisCocycle.cover F L)` and
  `φ.HasDiscrepancy (AutomorphicAction.conjugation (𝟙 G)) ξ` are as in the Markdown page of
  `Rational/TypeE8QuinticFieldReduction`: the last says that `H` is the twist of `G` by the
  cocycle `ξ` acting by inner automorphisms, with `φ` the identification over the cover.

## `TypeE8QuinticTwistTorusVanishingStatement`

```lean
def TypeE8QuinticTwistTorusVanishingStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F], TypeAFourCocycleVanishing F →
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (e : d.Vertex ≃ Fin 8),
      IsSimplyConnected G → IsAbsolutelyAlmostSimple G →
      (∀ a b, d.cartan a b = CartanMatrix.E 8 (e a) (e b)) → IsQuasiSplit G →
      ∀ (L : Type u) [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L],
        Module.finrank F L = 5 →
        ∀ (ξ : Cocycle G (GaloisCocycle.cover F L))
          (H : GroupScheme (Spec (CommRingCat.of F)))
          (φ : LocalGroupIso G H (GaloisCocycle.cover F L)),
          IsAffineHom H.X.hom → φ.HasDiscrepancy (AutomorphicAction.conjugation (𝟙 G)) ξ →
          ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ H),
            IsMaximalTorus j → IsAnisotropic T.toGrp →
            IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp →
            ξ.IsTrivial
```

Let `F` be a field of characteristic zero over which simply connected groups of type `A_4`
have trivial cocycles. Let `G` be a quasi-split simply connected absolutely almost-simple
group of type `E_8` over `F` (affine and locally of finite type), `L/F` a Galois extension of
degree `5`, `ξ` a cocycle of `G` on the cover `Spec L → Spec F`, and `H` an affine twist of
`G` by `ξ` acting by conjugation. If `H` has a maximal torus `j : T ⟶ H` which is
anisotropic over `F` and whose base change to `L` is a split torus, then `ξ` is trivial.

In Platonov–Rapinchuk's proof of Theorem 6.29 for `p = 5` (Section 6.8, printed
pp. 393–394), `F` is the maximal solvable `{2,3}`-extension `E` of a totally complex number
field and the torus is constructed in the anisotropic twist; Proposition 6.19 reduces the
triviality of `ξ` to that of the cocycles of the torus in the twist, which is
Proposition 6.25. The statement isolates this step for a field of characteristic zero with
the property of groups of type `A_4` that Proposition 6.25 uses. The construction of the
torus is not part of it.

## Proof

The theorem `typeE8QuinticTwistTorusVanishing` proceeds as follows.

1. The invariants of `G` are transported to `H` along the isomorphism
   `φ.toBaseChangeIso` of the base changes to `L`: `H` is simply connected
   (`isSimplyConnectedFieldExtension` and `isSimplyConnected_fieldExtension_iff`) and
   absolutely almost simple (`IsAbsolutelyAlmostSimple.baseChange_of_algebraicExtension`
   and `IsAbsolutelyAlmostSimple.of_fieldExtension`); `titsIndexExistence` gives Tits index
   data `dH` for `H`, and `LocalGroupIso.exists_cartanEquiv_of_finiteGaloisCover` gives a
   bijection of simple roots preserving Cartan pairings, so `dH` is numbered by the Cartan
   matrix of type `E_8`.
2. By Proposition 6.25, `typeE8QuinticAnisotropicTorusCocycle` (module
   `Rational/TypeE8QuinticAnisotropicTorusDecompositionProof`), applied to `H`, `T` and `L`,
   every cocycle of `T` on a finite Galois field cover of `Spec F` has trivial image in `H`.
3. The prescribed-torus form of Proposition 6.19,
   `LocalGroupIso.HasDiscrepancy.isTrivial_of_prescribedTwistTorus` (module
   `Rational/PureInnerTwistTorusReduction`), which needs `G` simply connected and
   quasi-split, `H` connected reductive and `F` infinite, gives the triviality of `ξ`.

## `typeE8QuinticCocycleVanishing_of_twistCases`

```lean
theorem typeE8QuinticCocycleVanishing_of_twistCases (F : Type u) [Field F] [CharZero F]
    (hA : TypeAFourCocycleVanishing F) (hiso : TypeE8QuinticIsotropicTwistVanishing F)
    (htor : TypeE8QuinticAnisotropicTwistTorus F) : TypeE8QuinticCocycleVanishing F
```

This is `typeE8QuinticFieldReduction` (module `Rational/TypeE8QuinticFieldReduction`) with
its hypothesis `TypeE8QuinticAnisotropicTorusCocycleStatement` discharged by
`typeE8QuinticAnisotropicTorusCocycle`. The three field properties are defined in that
module.

## Source

Platonov–Rapinchuk, *Algebraic Groups and Number Theory*, Section 6.8, printed
pp. 393–396 (one-based PDF pp. 403–406): the proof that `H¹(L/E, G₀)` is trivial, from the
application of Proposition 6.19 through Proposition 6.25.
