# Locally constant sheaves on contractible spaces have no higher cohomology

`TopologicalDerivedSections.isZero_ordinaryCohomology_of_contractible` states that for a
contractible topological space `X : TopCat.{u}`, a commutative ring `R` and an `R`-module `M`,
the ordinary cohomology `ordinaryCohomology X R (q + 1)` of the sheaf of locally constant
`M`-valued functions vanishes for every `q`. No separation hypothesis is used.

## Lifts into direct images

For `f : Y ⟶ X`, injective resolutions `K` of a sheaf `A` on `X` and `I` of `B` on `Y`, and
a coefficient map `c : A ⟶ f_* B`, `liftAlong f K I c` is a cochain map from `K` to the
termwise direct image `f_* I` lying over `c`. It is `AcyclicResolution.lift` with
augmentation `pushAug f I`; the terms of `f_* I` are injective because direct image preserves
injective objects. `augZero` is the degree-zero augmentation. `augZero_liftAlong` and
`augZero_comp_map` record the degree-zero compatibilities. `ι_comp_eq` reduces equality after
the augmentation to degree zero. Two maps out of `K` into a complex of injectives that agree
after the augmentation are homotopic (`AcyclicResolution.homotopyOfComp`).

## The argument

Fix a contraction `F` of `X` to a point `x₀` (Mathlib's `id_nullhomotopic`) and let
`H : cyl X ⟶ X` be `(x, t) ↦ F (t, x)`. Then `level X 0 ≫ H` is the identity and
`level X 1 ≫ H` factors through the one-point space, where `level X t` is the section
`x ↦ (x, t)`. Let `J` be an injective resolution of the locally constant sheaf on the
cylinder and `K = pushforwardResolution J`, an injective resolution of the locally constant
sheaf on `X` (module `IntervalResolution`).

- `levelHomotopy`: the lift of `J` along `level X t`, pushed back down along the projection,
  is an endomorphism of `K` over the identity, hence homotopic to `𝟙 K`. The direct image along
  `level X t` followed by the projection is definitionally the identity, and so is the
  composite of the coefficient maps.
- Let `θ` be the lift of `K` along `H`, and `χ t` the composite of `θ` with the direct image
  along `H` of the level-`t` lift. Global sections of a direct image are global sections on
  the source, so on cohomology of global sections `χ t` induces the map of `θ`, for both `t`
  (`homologyMap_global_comp_pushforward`, `levelHomotopy`).
- `homologyMap_of_eq_id`: since `level X 0 ≫ H = 𝟙 X`, `χ 0` lies over the identity and acts
  as the identity on cohomology.
- `homologyMap_of_eq_const`: since `level X 1 ≫ H` factors through the one-point space,
  `χ 1` is homotopic to a map factoring through global sections of an injective resolution on
  the point. Global sections on the point are exact (`globalSections_point_preservesHomology`;
  epimorphisms are surjective on global sections there because every open neighbourhood of
  the point is the whole space). Hence `χ 1` is zero on cohomology in positive degrees
  (`isZero_homology_point`).

The identity of the positive-degree cohomology of global sections of `K` is therefore zero,
and `InjectiveResolution.isoRightDerivedObj` identifies that cohomology with
`ordinaryCohomology X R (q + 1)`. This is the classical vanishing of constant-coefficient
sheaf cohomology on a contractible space, proved here through homotopy invariance for the
projection `X × [0,1] → X`.
