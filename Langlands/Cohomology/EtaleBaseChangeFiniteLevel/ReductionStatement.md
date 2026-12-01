# Reduction of finite-level descent of cohomology classes to degree zero and acyclicity

The module `Langlands.Cohomology.EtaleBaseChangeFiniteLevel.ReductionStatement`
states one proposition, `BaseChangeCohomologyFiniteLevelReductionStatement`:
the implication

```
BaseChangeSectionsFiniteLevelStatement →
  BaseChangeInjectiveAcyclicStatement →
    BaseChangeCohomologyFiniteLevelStatement
```

at the same `K`, `L`, `X`, `f`, `R` and derived-category instances. The
module states the implication and does not prove it.

## Objects

The namespace is `Langlands.Cohomology.EtaleBaseChangeFiniteLevel`. The
module imports `Langlands.Cohomology.EtaleBaseChangeFiniteLevel.SectionsStatement`
and `Langlands.Cohomology.EtaleBaseChangeFiniteLevel.InjectiveAcyclicStatement`,
which import `Langlands.Cohomology.EtaleBaseChangeFiniteLevel.Statement`.
The three propositions in the implication are:

- `BaseChangeSectionsFiniteLevelStatement` (module `SectionsStatement`): for
  a morphism `φ : B ⟶ C` of sheaves of `R`-modules on the small étale site of
  `X`, every `s ∈ Γ(X_L, π^* B)` with `(π^* φ)(s) = 0` is the image, under
  pullback along `p_E : X_L ⟶ X_E` followed by `p_E^* u_E^* B ≅ π^* B`, of
  some `s_E ∈ Γ(X_E, u_E^* B)` with `(u_E^* φ)(s_E) = 0`, for some
  intermediate field `E` finite over `K`.
- `BaseChangeInjectiveAcyclicStatement` (module `InjectiveAcyclicStatement`):
  for every injective sheaf `I` on `X`, `H^{q+1}(X_L, π^* I) = 0` for all
  `q`.
- `BaseChangeCohomologyFiniteLevelStatement` (module `Statement`): every class
  of `H^d(X_L, π^* A)` is the image, under pullback along `p_E` followed by
  `p_E^* u_E^* A ≅ π^* A`, of a class of `H^d(X_E, u_E^* A)` for some
  intermediate field `E` finite over `K`.

## The proposition

```lean
def BaseChangeCohomologyFiniteLevelReductionStatement [Algebra.IsSeparable K L]
    [QuasiCompact f] [QuasiSeparated f]
    [HasDerivedCategory.{wL} (ModuleSheaf (geometricScheme (L := L) f) R)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} R)] : Prop :=
  BaseChangeSectionsFiniteLevelStatement (L := L) f R →
    BaseChangeInjectiveAcyclicStatement (L := L) f R →
      BaseChangeCohomologyFiniteLevelStatement (L := L) f R
```

The binders are those of `BaseChangeCohomologyFiniteLevelStatement`,
including the universe parameters `wL` and `wR` of its derived-category
instances; the two inputs do not use derived categories.

## Provenance and argument

The proposition is internal: it records how the finite-level descent of
cohomology classes (the surjectivity half of SGA 4, Exposé VII,
Corollaire 5.8, registered scan `sga4-1972-tome2-verdier-v-original-scan`,
printed p.362, PDF p.364) follows from its degree-zero case and from the
acyclicity of inverse images of injective sheaves. The argument is the
standard computation of cohomology by acyclic resolutions:

1. Let `A ⟶ I^•` be an injective resolution in `ModuleSheaf X R`. Inverse
   image is exact, so `π^* A ⟶ π^* I^•` is a resolution, and by
   `BaseChangeInjectiveAcyclicStatement` its terms are acyclic for global
   sections on `X_L`. Hence `H^d(X_L, π^* A)` is computed by the complex
   `Γ(X_L, π^* I^•)`, through the comparison with any injective resolution of
   `π^* A` (in the Library, `AcyclicResolutionComparisonStatement` of
   `Langlands.Cohomology.AcyclicResolution.Statement`, with its proof
   `acyclicResolutionComparisonStatement`). So a class `c` is represented by a
   cocycle `z ∈ Γ(X_L, π^* I^d)` with `(π^* ∂)(z) = 0`, where
   `∂ : I^d ⟶ I^{d+1}` is the differential.
2. By `BaseChangeSectionsFiniteLevelStatement` with `φ = ∂`, there are `E`
   finite over `K` and `z_E ∈ Γ(X_E, u_E^* I^d)` with
   `(u_E^* ∂)(z_E) = 0` that maps to `z`.
3. Since `E / K` is finite separable, `u_E` is étale, so `u_E^* I^•` is an
   injective resolution of `u_E^* A`, and `z_E` is a cocycle of
   `Γ(X_E, u_E^* I^•)`; let `c_E` be its class in `H^d(X_E, u_E^* A)`.
4. The pullback along `p_E` on cohomology, computed from the injective
   resolution `u_E^* I^•` of `u_E^* A` and the resolution
   `p_E^* u_E^* I^• ≅ π^* I^•` of `π^* A`, is the map induced by section
   pullback on cocycles. It sends `c_E` to the class of the image of `z_E`,
   which is `z`, so to `c`.

## Registered source

| Source ID | Locations |
| --- | --- |
| `sga4-1972-tome2-verdier-v-original-scan` | Exposé VII: Corollaire 5.8 (printed p.362, PDF p.364) |

## Checks

`lean_check` of the three modules `SectionsStatement`,
`InjectiveAcyclicStatement` and `ReductionStatement` compiles them without
errors and reports that `BaseChangeCohomologyFiniteLevelReductionStatement`
returns `Prop`.
