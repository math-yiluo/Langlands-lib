# Reduction of `H¹ = 1` for quasi-split `E₈` over totally complex fields

Module: `Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8Reduction`.

The module states `NumberFieldTotallyComplexQuasiSplitTypeE8ReductionStatement` and proves it
as `numberFieldTotallyComplexQuasiSplitTypeE8_of_inputs`. The statement is the implication

```lean
TypeE8MaximalTorusCocycleOrderStatement.{u} →
  NumberFieldTorusCocycleCyclotomicSplittingStatement.{u} →
    NumberFieldTotallyComplexTypeE8QuadraticCubicStatement.{u} →
      NumberFieldTotallyComplexTypeE8QuinticStatement.{u} →
        NumberFieldTotallyComplexQuasiSplitTypeE8Statement.{u}
```

Its conclusion is the statement `NumberFieldTotallyComplexQuasiSplitTypeE8Statement` of the
module `Rational/NumberFieldTypeE8TotallyComplexInputs`: over a totally complex number field
`K`, every cocycle of a quasi-split, simply connected, absolutely almost-simple group `G` of
type `E₈` (with Tits index data `d` and a numbering `e : d.Vertex ≃ Fin 8` of its simple
vertices matching `CartanMatrix.E 8`) on a finite Galois field cover `Spec L → Spec K` is
trivial. The four premises are:

- `TypeE8MaximalTorusCocycleOrderStatement` (module
  `Rational/NumberFieldTotallyComplexTypeE8TowerInputs`) bounds the order of a cocycle class
  of a maximal torus of a simply connected, absolutely almost-simple group of type `E₈` over
  a characteristic-zero field. On a finite Galois cover the cocycle has a trivial
  `2^a 3^b 5^c`-th power (Platonov–Rapinchuk, Proposition 6.21).
- `NumberFieldTorusCocycleCyclotomicSplittingStatement` (module
  `Rational/NumberFieldTorusCyclotomicSplitting`) applies to a torus cocycle over a number
  field `K` whose `m`-th power is trivial for some `m > 0`. It gives an `N > 0` whose
  prime factors divide `m`, such that the cocycle becomes trivial over every field
  extension of `K` containing a primitive `N`-th root of unity (Platonov–Rapinchuk,
  Proposition 6.20 and Lemma 6.20).
- `NumberFieldTotallyComplexTypeE8QuadraticCubicStatement` and
  `NumberFieldTotallyComplexTypeE8QuinticStatement` (module
  `Rational/NumberFieldTotallyComplexTypeE8TowerInputs`) assert triviality on Galois covers
  of degree `2`, `3` and `5` for the quasi-split groups over totally complex number fields
  in the conclusion (Platonov–Rapinchuk, Theorem 6.29).

The premises are not proved in this module. The proof follows the derivation of
`H¹(K, G₀) = 1` on printed pp. 377–378 of Platonov–Rapinchuk.

## Auxiliary results

- The private lemma `isQuasiSplit_baseChange`: quasi-splitness persists along an algebraic
  field extension. Connected reductivity persists by
  `IsConnectedReductive.baseChange_of_algebraicExtension`, and the base change of a
  geometric Borel subgroup is one by `IsGeometricBorelSubgroup.baseChange`.
- `typeE8PrimeCyclic_intermediateField`: the premises for degrees `2`, `3` and `5` apply to
  the base change `G_F` of `G` to every finite intermediate field `F` of
  `SeparableClosure K / K`: every cocycle of `G_F` on a finite Galois cover
  `Spec F₁ → Spec F` of degree `2`, `3` or `5` is trivial. The field `F` is a totally complex
  number field (`NumberField.of_module_finite`, `NumberField.isTotallyComplex_of_algebra`).
  Tits index data for `G_F` with the same Cartan pairings come from
  `TitsIndexData.separableScalarExtension`, using the separable closure of `K` as a separable
  closure of `F`. Simple connectedness, absolute almost-simplicity and quasi-splitness pass
  to `G_F` by `isSimplyConnected_fieldExtension_iff`,
  `IsAbsolutelyAlmostSimple.baseChange_of_algebraicExtension` and the lemma above.
- `prime_dvd_totient_of_smooth235`: if every prime factor of `N` is `2`, `3` or `5`, then
  so is every prime factor `q` of `φ(N)`. By `GaloisCocycle.prime_dvd_totient` (module
  `Rational/SolvableCocycleDescent`), `q` divides `N` or `p − 1` for a prime factor `p` of
  `N`; and `p − 1 ∈ {1, 2, 4}`, whose only prime factor is `2`.

## Proof of `numberFieldTotallyComplexQuasiSplitTypeE8_of_inputs`

Fix `K`, `G` with its hypotheses, a finite Galois extension `L/K` and a cocycle `ξ` of `G`
on `Spec L → Spec K`.

1. `G` is semisimple (`IsSimplyConnected.isSemisimple`) and quasi-split, so the theorem
   `quasiSplitCocycleTorusReduction` gives a torus reduction `R` of `ξ`: a finite Galois
   extension `M₀ = R.carrier` of `K` with a refinement `r : Spec M₀ → Spec L`, a cochain
   `c` over `Spec M₀`, and a closed subgroup inclusion `i : T → G` of a `K`-torus `T`
   such that the twist by `c` of the refinement of `ξ` takes values in `T`. The resulting
   cocycle `τ₀ = R.torusCocycle` of `T` satisfies `τ₀.map i = (ξ.refine r).twist c` on every
   test scheme (`Cocycle.lift_toFun`). A torus is commutative (`IsTorus.isCommMonObj`), so
   `T` is a commutative group scheme.
2. By `exists_maximalTorus_extension_of_finiteType`, `i` factors as `i = f ≫ j` through a
   maximal torus `j : T' → G`. Put `τ = τ₀.map f`, a cocycle of `T'` on `Spec M₀ → Spec K`.
3. The order premise gives `a, b, c` such that the `2^a 3^b 5^c`-th power of `τ` is
   trivial. The cyclotomic premise, with `m = 2^a 3^b 5^c`, gives `N > 0` whose prime
   factors divide `2^a 3^b 5^c`, hence are `2`, `3` or `5`, such that `τ` becomes trivial
   over every field containing a primitive `N`-th root of unity.
4. The separable closure of `K` contains a primitive `N`-th root of unity `ζ`
   (`HasEnoughRootsOfUnity`), so `τ` becomes trivial over `K⟮ζ⟯`. Then so does `τ.map j`
   (`Cocycle.isTrivial_baseChangePullback_map`).
5. The theorem `GaloisCocycle.isTrivial_of_cyclotomic_of_baseChangePullback_isTrivial`
   (module `Rational/SolvableCocycleDescent`), with the property `q = 2 ∨ q = 3 ∨ q = 5` of
   primes, applies to the cocycle `τ.map j` of `G` on `Spec M₀ → Spec K`: its hypothesis on
   prime-degree covers over finite intermediate fields is
   `typeE8PrimeCyclic_intermediateField`, and its hypothesis on the prime factors of
   `φ(N)` is `prime_dvd_totient_of_smooth235`. Hence `τ.map j` is trivial. That theorem
   descends along a tower of cyclic extensions of degree `2`, `3` and `5` from `K` to
   `K⟮ζ⟯`, using the inflation–restriction sequence at each step.
6. Since `f ≫ j = i`, the cocycle `τ.map j` has the same values as `(ξ.refine r).twist c`,
   which is therefore trivial (`Cocycle.IsTrivial.congr`). Hence the refinement of `ξ` is
   trivial (`Cocycle.IsTrivial.of_twist`), and so is `ξ`, because the refinement
   `Spec M₀ → Spec L` is fpqc (`Cocycle.isTrivial_refine_iff`).

## Source

V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory* (1994), registered as
`platonov-rapinchuk-1994-algebraic-groups-number-theory`; printed page `p` is PDF page
`p + 10`. In §6.8, printed pp. 377–378, take a class in `H¹(K, G₀)` for a quasi-split simply
connected group `G₀` of type `E₈` over a totally imaginary number field `K`. Proposition 6.19
gives a maximal `K`-torus `T` and a lift of the class to the abelian group `H¹(K, T)`.
Proposition 6.21 gives the lift order `2^a 3^b 5^c`. Proposition 6.20 and Lemma 6.20 give
a finite cyclotomic extension of `K` over which the torus lift becomes trivial. Its image
in `H¹(K, G₀)` thus becomes trivial over the same field. Theorem 6.29 and
inflation–restriction then descend triviality along a tower of cyclic extensions of
degree `2`, `3` and `5`. The Lean proof uses natural cocycles on finite Galois covers and
takes the tower inside `K⟮ζ⟯/K`.
