# Étale cohomology classes of a separable algebraic base change come from finite level

The module `Langlands.Cohomology.EtaleBaseChangeFiniteLevel.Statement`
defines the base changes of a scheme over a field `K` to the intermediate
fields of an extension `L / K`, and states one proposition,
`BaseChangeCohomologyFiniteLevelStatement`: every étale cohomology class of
`X_L` with coefficients pulled back from `X` comes from `X_E` for some
intermediate field `E` that is finite over `K`. This is the surjectivity half
of SGA 4, Exposé VII, Corollaire 5.8, for the projective system of the
schemes `X_E`. The module states the proposition and does not prove it.

## Objects

The namespace is `Langlands.Cohomology.EtaleBaseChangeFiniteLevel`. All
schemes, fields and the coefficient ring live in one universe `u`.

- `K L : Type u` are fields with `[Algebra K L]`, `X : Scheme.{u}` and
  `f : X ⟶ Spec (CommRingCat.of K)`.
- `geometricScheme f` is `X_L = pullback f (Spec.algebraMap K L)`, the fiber
  product `X ×_{Spec K} Spec L`, and `geometricProjection f` is its first
  projection `π : X_L ⟶ X`. (`L` is an implicit argument, written
  `(L := L)` in the Lean source.)
- For `E : IntermediateField K L`, `levelScheme f E` is
  `X_E = pullback f (Spec.algebraMap K E)`, the fiber product
  `X ×_{Spec K} Spec E`, and `levelProjection f E` is its first projection
  `u_E : X_E ⟶ X`. Here `E` is used as the field `↥E` with its `K`-algebra
  structure.
- `specAlgebraMap_comp E` proves
  `Spec.algebraMap E L ≫ Spec.algebraMap K E = Spec.algebraMap K L`.
- `levelMap f E` is `p_E : X_L ⟶ X_E`, the `pullback.lift` of the first
  projection of `X_L` and of its second projection followed by
  `Spec L ⟶ Spec E`. So it is the identity on the factor `X` and
  `Spec L ⟶ Spec E` on the second factor. The lemmas
  `levelMap_levelProjection` (`p_E ≫ u_E = π`) and `levelMap_snd` record
  the two components.
- `R : Type u` is a commutative ring. `ModuleSheaf X R`
  (`Langlands.Geometry.EtaleDerivedSections`) is the category of sheaves of
  `R`-modules on Mathlib's small étale site `X.smallEtaleTopology`.
- `inverseImage g R` (`Langlands.Geometry.EtaleInverseImage`) is the inverse
  image of such sheaves along a morphism of schemes `g`, the left adjoint of
  the direct image. `inverseImageComp R a b : a^* ⋙ b^* ≅ (b ≫ a)^*` and
  `inverseImageCongr R (e : a = a')` are its canonical comparison
  isomorphisms.
- `levelCoefficientIso f R E A` is the canonical isomorphism
  `p_E^* u_E^* A ≅ π^* A`, the composite of
  `(inverseImageComp R u_E p_E).app A` and of the transport
  `(inverseImageCongr R (levelMap_levelProjection f E)).app A`.
- `cohomology Y R d` (`Langlands.Geometry.EtaleDerivedSections`) is the
  `d`-th right derived functor of global sections on `ModuleSheaf Y R`,
  computed with injective resolutions. It does not use a derived category.
- `cohomologyPullbackWithCoefficients g R d α`
  (`Langlands.Geometry.EtaleDerivedGlobalPullback`), for `g : Z ⟶ Y` and a
  sheaf morphism `α : g^* F ⟶ G`, is the composite
  `H^d(Y, F) ⟶ H^d(Z, g^* F) ⟶ H^d(Z, G)` of the pullback
  `cohomologyPullback g R d` and of `cohomology Z R d` applied to `α`. The
  pullback is constructed from the derived inverse-image/direct-image
  adjunction on bounded-below derived categories, so it uses
  `HasDerivedCategory` instances for `ModuleSheaf Y R`, `ModuleSheaf Z R` and
  `ModuleCat R`.

## The proposition

```lean
def BaseChangeCohomologyFiniteLevelStatement [Algebra.IsSeparable K L]
    [QuasiCompact f] [QuasiSeparated f]
    [HasDerivedCategory.{wL} (ModuleSheaf (geometricScheme (L := L) f) R)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} R)] : Prop :=
  ∀ (A : ModuleSheaf X R) (d : ℕ)
    (c : (cohomology (geometricScheme (L := L) f) R d).obj
      ((inverseImage (geometricProjection (L := L) f) R).obj A)),
    ∃ (E : IntermediateField K L), FiniteDimensional K E ∧
      letI := HasDerivedCategory.standard (ModuleSheaf (levelScheme f E) R)
      ∃ cE : (cohomology (levelScheme f E) R d).obj
          ((inverseImage (levelProjection f E) R).obj A),
        (cohomologyPullbackWithCoefficients (levelMap f E) R d
          (levelCoefficientIso f R E A).hom).hom cE = c
```

In words: let `L / K` be a separable algebraic extension (Mathlib's
`Algebra.IsSeparable` includes algebraicity) and `f : X ⟶ Spec K`
quasi-compact and quasi-separated. Then for every sheaf `A` of `R`-modules
on the small étale site of `X`, every degree `d` and every class
`c ∈ H^d(X_L, π^* A)`, there are an intermediate field `E` with
`[E : K] < ∞` and a class `c_E ∈ H^d(X_E, u_E^* A)` such that `c` is the
image of `c_E` under pullback along `p_E` followed by the canonical
isomorphism `p_E^* u_E^* A ≅ π^* A`.

The derived-category instances for `ModuleSheaf X_L R` and `ModuleCat R`
are binders, with independent universe parameters `wL` and `wR`. The field
`E` is quantified inside the proposition, so no instance binder can refer to
`X_E`; the proposition uses Mathlib's `HasDerivedCategory.standard` for
`ModuleSheaf X_E R`. These instances fix the sizes of the localizations used
to construct `cohomologyPullback`; the modules `cohomology Y R d` do not
depend on them.

## Source

SGA 4 Tome 2 (Lecture Notes in Mathematics 270), Exposé VII, §5, in the
registered scan `sga4-1972-tome2-verdier-v-original-scan`:

- *Théorème 5.7* (printed p.361, PDF p.363). Let `(X_i)_{i ∈ I}` be a
  projective system of schemes indexed by a filtered preordered set, with
  affine transition morphisms `u_ij : X_j ⟶ X_i` (so that
  `X = lim X_i` exists, 5.1), and with every `X_i` quasi-compact and
  quasi-separated. Let `F` be an abelian sheaf on the fibred site over
  `I` whose fibre at `i` is the restricted étale site of `X_i`, that is, a
  compatible system of sheaves `F_i` on the `X_i`, and let
  `F_∞ = colim_i u_i^*(F_i)` on `X`, where `u_i : X ⟶ X_i` is the canonical
  morphism. Then the canonical homomorphisms
  `colim_i H^n(X_i, F_i) ⟶ H^n(X, F_∞)` are isomorphisms.
- *Corollaire 5.8* (printed p.362, PDF p.364). With the same hypotheses,
  let `i₀ ∈ I`, `F_{i₀}` an abelian sheaf on `X_{i₀}`,
  `F_i = u_{i₀ i}^*(F_{i₀})` for `i ≥ i₀` and `F_∞ = u_{i₀}^*(F_{i₀})`.
  Then `colim_i H^n(X_i, F_i) ⟶ H^n(X, F_∞)` are isomorphisms.
- *Corollaire 3.2* (printed p.351, PDF p.353). For a quasi-separated `X`,
  the restricted étale site, formed by the étale `X`-schemes of finite
  presentation over `X`, has the same sheaves as the étale site of `X`:
  restriction is an equivalence of categories.

### How the proposition is a case of Corollaire 5.8

Take for `I` the set of intermediate fields `E` of `L / K` with
`[E : K] < ∞`, ordered by inclusion. It is filtered: two such fields lie in
their compositum, which is again finite over `K`. Let `X_i` be `X_E`, with
transition morphisms `X_{E'} ⟶ X_E` for `E ⊆ E'` induced by
`Spec E' ⟶ Spec E`.

1. *Hypotheses of 5.7.* The scheme `X` is quasi-compact and quasi-separated,
   since `f` is and `Spec K` is affine. The morphism `X_E ⟶ Spec E` is a
   base change of `f`, hence quasi-compact and quasi-separated, and
   `Spec E` is affine, so `X_E` is quasi-compact and quasi-separated. The
   transition morphisms are base changes of the affine morphisms
   `Spec E' ⟶ Spec E`, hence affine.
2. *The limit is `X_L`.* Since `L / K` is algebraic, every element of `L`
   lies in some `E`, so `L` is the filtered union of the `E` and
   `Spec L = lim Spec E`. Fiber products commute with these limits, so
   `X ×_{Spec K} Spec L = lim X_E`, with canonical morphisms `p_E`.
3. *Coefficients.* Take `i₀ = K` (the field `⊥`), where `X_⊥ ⟶ X` is an
   isomorphism, and `F_{i₀} = A`. Then `F_E` is `u_E^* A` and `F_∞` is
   `π^* A`, up to the canonical isomorphisms between iterated inverse
   images. The component at `E` of the canonical map of 5.8 is pullback
   along `p_E` followed by `p_E^* u_E^* A ≅ π^* A`.
4. *Conclusion.* Corollaire 5.8 says that
   `colim_E H^d(X_E, u_E^* A) ⟶ H^d(X_L, π^* A)` is an isomorphism. In a
   filtered colimit of modules every element of the colimit comes from some
   stage, so surjectivity is exactly the proposition. The proposition does
   not state injectivity.

### Comparison with the Lean objects

These identifications are derived; they combine the cited results.

- *Sites.* Mathlib's `smallEtaleTopology` on `X.Etale`, the category of all
  étale `X`-schemes with jointly surjective families as coverings, is the
  étale site of SGA 4 VII 1.2. By Corollaire 3.2 it has the same sheaves as
  the restricted étale site used in 5.7, since every `X_E` is
  quasi-separated.
- *Coefficients.* SGA 4 computes cohomology of abelian sheaves; the Lean
  cohomology uses sheaves of `R`-modules. They agree: an injective sheaf of
  `R`-modules is flasque (SGA 4 V 4.6), flasqueness depends only on the
  underlying abelian sheaf (V 4.4), and flasque sheaves are acyclic (V 4.1;
  printed pp.28-31, PDF pp.30-33). So an injective resolution of `R`-module
  sheaves is an acyclic resolution of the underlying abelian sheaves and
  computes their cohomology. The comparison maps of 5.8 are then
  `R`-linear.
- *Pullback maps.* The Lean `cohomologyPullback g R d` and the pullback
  map of SGA 4 are both morphisms of δ-functors in the coefficient sheaf,
  from `H^•(Y, -)` to `H^•(Z, g^*(-))`, and they agree in degree zero; the
  source is a universal δ-functor, so they agree in all degrees. In
  particular the proposition holds for every choice of the derived-category
  instances or for none.
- *Inverse image.* The Lean `inverseImage` is left adjoint to the direct
  image, so it agrees with the inverse image of SGA 4 up to canonical
  isomorphism.

### Choices of scope

- Separability of `L / K` is not needed in SGA 4; algebraicity suffices.
  The proposition assumes `Algebra.IsSeparable K L`, which covers the
  algebraic closure of a field of characteristic zero. With separability
  every `X_E ⟶ X` is finite étale, so the `X_E` are objects of the étale
  site of `X`.
- The proposition states only that the colimit map is surjective.
- The degree `d` and the ring `R` are arbitrary; no finiteness, torsion or
  characteristic hypothesis is made.

## Registered source

| Source ID | Locations |
| --- | --- |
| `sga4-1972-tome2-verdier-v-original-scan` | Exposé VII: Corollaire 3.2 (printed p.351, PDF p.353), Théorème 5.7 (printed p.361, PDF p.363), Corollaire 5.8 (printed p.362, PDF p.364); Exposé V: 4.1, 4.4, 4.6 (printed pp.28-31, PDF pp.30-33) |

## Checks

`lean_check` of the module compiles it without errors and reports that
`BaseChangeCohomologyFiniteLevelStatement` returns `Prop`.
