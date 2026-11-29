# The Tate twist is trivial over a separably closed field

The module `Langlands.Correspondence.Laumon.GeometricTateTwistTrivial` shows that the Tate twists
`ℚ̄_ℓ(d)` become the unit after pullback to a scheme over a separably closed field in which `ℓ`
is invertible, and specializes this to the pullback from `Spec k` to `Spec k̄` for a finite
field `k`.

The objects are those of the pro-étale formalism of the dependency package `WeilConjectures`:
`tateTwist X ℓ d` is the module object `ℚ̄_ℓ,X(d)` over the condensed ring `ℚ̄_ℓ` on the
pro-étale site of a scheme `X`, `tateTwistDerived X ℓ d` is the same module placed in degree `0`
of the derived category, `CondensedRing.upperStar` is the pullback of module objects along a
morphism of schemes and `leftDerivedFunctor` its total left derived functor, and
`boundedConstructibleTateTwist ℓ X d n` is `ℚ̄_ℓ,X(d)⟦n⟧` as a bounded constructible complex.
`𝟙` is the unit of the module category or of its derived category.

## Origin

The Tate module `ℤ_ℓ(1) = lim μ_{ℓⁿ}` of a scheme over a field `K` is trivialized by a system
`(ζₙ)` of primitive `ℓⁿ`-th roots of unity of `K` with `ζₙ₊₁^ℓ = ζₙ`, and a separably closed
field in which `ℓ` is invertible has such a system. This is the standard reason why Tate twists
play no role in geometric statements, that is, statements after base change to `k̄`. An example
is the rank and the concentration in one degree of the Gauss sum complex in Laumon,
*Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil*, Publ.
Math. IHÉS 65 (1987), Proposition (1.4.3.2)(i), p. 150. The definitions here are derived from
that standard fact; they are not taken from a numbered statement of the source.

## Definitions

In the namespace `AlgebraicGeometry.ProEtale`, for a prime `ℓ`, a weakly étale morphism of
schemes `g : U ⟶ X`, a separably closed field `K` in which `ℓ` is invertible, and a morphism
`f : U ⟶ Spec K`:

- `upperStarMapModTateTwistOneIsoUnitOfSepClosed ℓ g f`: the pullback of `ℚ̄_ℓ,X(1)` along `g`,
  as a module over the pulled back ring `g^* ℚ̄_ℓ,X`, is isomorphic to the unit.
- `upperStarTateTwistIsoUnitOfSepClosed ℓ g f d`, for `d : ℤ`: an isomorphism
  `(CondensedRing.upperStar _ g).obj (tateTwist X ℓ d) ≅ 𝟙` of module objects over the condensed
  ring `ℚ̄_ℓ` on `U`.
- `leftDerivedUpperStarTateTwistDerivedIsoUnitOfSepClosed ℓ g f d`: an isomorphism
  `(CondensedRing.upperStar _ g).leftDerivedFunctor.obj (tateTwistDerived X ℓ d) ≅ 𝟙` in the
  derived category of module objects on `U`.
- `leftDerivedUpperStarShiftTateTwistDerivedIsoOfSepClosed ℓ g f d n`, for `d n : ℤ`: an
  isomorphism from the derived pullback of `(tateTwistDerived X ℓ d)⟦n⟧` to `𝟙⟦n⟧`.

In the namespace `Langlands.Henniart.Laumon`, for a finite field `k` whose characteristic is
different from `ℓ`, with `π : Spec k̄ ⟶ Spec k` the morphism
`Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))` and `fourierBase k` the
scheme `Spec k` over itself:

- `geometricTateTwistIso k ℓ d n`: an isomorphism from the derived pullback along `π` of
  `(boundedConstructibleTateTwist ℓ (fourierBase k) d n).obj` to `𝟙⟦n⟧`.
- `geometricTateTwistZeroIso k ℓ d`: an isomorphism from the derived pullback along `π` of
  `(boundedConstructibleTateTwist ℓ (fourierBase k) d 0).obj` to `𝟙`.

The isomorphisms depend on the choice of the system `(ζₙ)`, which is made with
`Classical.choose`; no compatibility with other trivializations is stated.

## Statement

- `AlgebraicGeometry.weaklyEtale_specMap_algebraMap_algebraicClosure k`, for a perfect field `k`:
  the morphism `Spec k̄ ⟶ Spec k` is weakly étale.

## Constructions and proof

`upperStarMapModTateTwistOneIsoUnitOfSepClosed` applies the dependency's
`upperStarMapModTateModuleIsoUnit` (the Tate module is trivial over a base with a compatible
system of primitive `ℓⁿ`-th roots of unity) to the system given by
`IsSepClosed.exists_isPrimitiveRoot_pow_eq`, and then `upperStarMapModExtendScalarsIsoUnit` for
the extension of scalars from `ℤ_ℓ` to `ℚ̄_ℓ` that defines `ℚ̄_ℓ(1)`.

`upperStarTateTwistIsoUnitOfSepClosed` passes from `ℚ̄_ℓ(1)` to `ℚ̄_ℓ(d)` with
`upperStarMapModTateTwistIsoUnit` (tensor powers for `d ≥ 0`, the dual for `d < 0`). The
pullback `CondensedRing.upperStar` is, by definition, the pullback of modules over
`g^* ℚ̄_ℓ,X` followed by extension of scalars along `g^* ℚ̄_ℓ,X ⟶ ℚ̄_ℓ,U`; extension of scalars
is strong monoidal, so it sends the unit to the unit.

`leftDerivedUpperStarTateTwistDerivedIsoUnitOfSepClosed` uses that the pullback of module
objects is exact: its left derived functor is the degreewise pullback
(`CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory`), which commutes with the functor
"place in degree `0`"; the unit of the derived category is the unit module placed in degree `0`
(`DerivedCategory.singleFunctorObjUnitIso`). The shifted version composes with the commutation
of the derived pullback with shifts.

For `weaklyEtale_specMap_algebraMap_algebraicClosure`, the algebraic closure of a perfect field
is a separable algebraic extension, hence an ind-étale algebra
(`Algebra.IndEtale.of_isSeparable`), and ind-étale algebras are weakly étale.

`geometricTateTwistIso` is the shifted isomorphism for `g = π`, `K = k̄` and `f` the identity of
`Spec k̄`; `ℓ` is invertible in `k̄` because the characteristic of `k` is not `ℓ`.
`geometricTateTwistZeroIso` composes it with `𝟙⟦0⟧ ≅ 𝟙`.
