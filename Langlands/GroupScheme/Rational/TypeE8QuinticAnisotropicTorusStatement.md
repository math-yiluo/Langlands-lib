# Anisotropic maximal tori of type `E_8` split by a quintic extension

Module: `Langlands.GroupScheme.Rational.TypeE8QuinticAnisotropicTorusStatement`.

The module defines one field property and states one proposition, Platonov–Rapinchuk,
Proposition 6.25, in a slightly more general form explained below. It contains no theorem;
the proposition is stated and not proved here.

## Notation

- `TitsIndexData G` (module `Reductive/TitsIndex`) is the actual Tits index of `G`; its
  `Vertex` type numbers the simple roots of `G` over a separable closure, and
  `d.cartan a b` is the Cartan pairing of the simple roots `a` and `b`. A bijection
  `e : d.Vertex ≃ Fin n` with `d.cartan a b = CartanMatrix.X n (e a) (e b)` says that the
  absolute root system of `G` has type `X_n` (Mathlib's `CartanMatrix.A`, `CartanMatrix.E`).
- `Cocycle T (GaloisCocycle.cover F M)` is a natural cocycle of `T` on the cover
  `Spec M → Spec F` (module `TorsorCocycle`); for a finite Galois extension `M/F` it is a
  Galois cocycle of `Gal(M/F)` with values in `T(M)`. `ζ.map i` is its image under the
  homomorphism `i`, and `IsTrivial` says that the cocycle is the coboundary of one point over
  `Spec M`, that is, its class in `H¹(M/F, -)` is trivial (`GaloisCocycle.isTrivial_iff`).
  Since inflation `H¹(M/F, G(M)) → H¹(F, G)` is injective, quantifying over all finite
  Galois `M/F` amounts to a statement about `H¹(F, -)`.
- `IsMaximalTorus i` (module `Torus/Maximal`) says that `i : T ⟶ G` is a closed subgroup,
  `T` is a torus, and `i` factors through no strictly larger closed `F`-torus of `G`.
- `IsAnisotropic T.toGrp` (module `Rational/SplitTorus`) says that the split rank of `T` is
  zero, that is, `T` contains no nontrivial split `F`-torus; for a torus this is the
  absence of nontrivial characters defined over `F`. The hypothesis `IsSplitTorus` of the
  base change of `T` along `F → L` says that `T` splits over `L`.

## `TypeAFourCocycleVanishing`

```lean
def TypeAFourCocycleVanishing (F : Type u) [Field F] : Prop :=
  ∀ (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (d : TitsIndexData H) (e : d.Vertex ≃ Fin 4),
    IsSimplyConnected H → IsAbsolutelyAlmostSimple H →
    (∀ a b, d.cartan a b = CartanMatrix.A 4 (e a) (e b)) →
    ∀ (M : Type u) [Field M] [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
      (ζ : Cocycle H (GaloisCocycle.cover F M)), ζ.IsTrivial
```

Over `F`, every simply connected absolutely almost-simple group of type `A_4` has trivial
Galois cohomology `H¹(F, H) = 1`, tested on finite Galois covers. No condition is placed on
the action of the Galois group on the Dynkin diagram, so inner and outer forms are both
covered. This is the property of the field that the source uses in the proof of
Proposition 6.25, where `H¹(E, G(α)) = 1` for the groups `G(α)` of type `A_4` constructed
there.

## `TypeE8QuinticAnisotropicTorusCocycleStatement`

```lean
def TypeE8QuinticAnisotropicTorusCocycleStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F], TypeAFourCocycleVanishing F →
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (e : d.Vertex ≃ Fin 8),
      IsSimplyConnected G → IsAbsolutelyAlmostSimple G →
      (∀ a b, d.cartan a b = CartanMatrix.E 8 (e a) (e b)) →
      ∀ (L : Type u) [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L],
        Module.finrank F L = 5 →
        ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G),
          IsMaximalTorus i → IsAnisotropic T.toGrp →
          IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp →
          ∀ (M : Type u) [Field M] [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
            (ζ : Cocycle T.toGrp (GaloisCocycle.cover F M)), (ζ.map i).IsTrivial
```

Let `F` be a field of characteristic zero with `TypeAFourCocycleVanishing F`, let `G` be a
simply connected absolutely almost-simple group of type `E_8` over `F`, and let `L/F` be a
Galois extension of degree `5`. If `i : T ⟶ G` is a maximal `F`-torus that is anisotropic
over `F` and split over `L`, then the map `H¹(F, T) → H¹(F, G)` induced by `i` is trivial:
every cocycle of `T` on a finite Galois cover `Spec M → Spec F` has trivial image in `G`.

## Relation to the source

Platonov–Rapinchuk, Section 6.8, Proposition 6.25 (printed p. 394, proof on pp. 394–396),
states that `φ : H¹(E, T) → H¹(E, G₀)` is trivial, where `E` is the maximal solvable
`{2,3}`-extension of a totally complex number field, `G₀` is the split simply connected
group of type `E_8` over `E`, and `T ⊂ G₀` is an `E`-anisotropic maximal `E`-torus split by
a cyclic extension `L/E` of degree `5`. The statement here differs in two ways.

- The field `E` is replaced by any field `F` of characteristic zero with
  `TypeAFourCocycleVanishing F`. The proof in the source uses the field `E` only through
  `H¹(E, G(α)) = 1` for the simply connected groups `G(α)` of type `A_4` generated by the
  root subgroups of the Galois orbit of a root `α` of `T`, both for `T` and for the conjugate
  tori `gTg⁻¹` arising in its induction.
- The split group `G₀` is replaced by any simply connected absolutely almost-simple group of
  type `E_8`. The proof in the source never uses that `G₀` is split. The general form serves
  the version of Platonov–Rapinchuk, Proposition 6.19, proved in the module
  `Rational/PureInnerTwistTorusReduction`
  (`LocalGroupIso.HasDiscrepancy.isTrivial_of_prescribedTwistTorus`), whose hypothesis
  concerns the cocycles of a prescribed maximal torus of the twisted group rather than of
  the quasi-split group.

A Galois extension of prime degree `5` is cyclic, so `L/F` is cyclic as in the source.
