# Injective sheaves become acyclic on a separable algebraic base change

The module `Langlands.Cohomology.EtaleBaseChangeFiniteLevel.InjectiveAcyclicStatement`
states one proposition, `BaseChangeInjectiveAcyclicStatement`: for every
injective sheaf `I` of `R`-modules on the small étale site of `X`, the
inverse image `π^* I` along `π : X_L ⟶ X` has vanishing étale cohomology on
`X_L` in all positive degrees. The module states the proposition and does
not prove it.

## Objects

The namespace is `Langlands.Cohomology.EtaleBaseChangeFiniteLevel`; the
module imports `Langlands.Cohomology.EtaleBaseChangeFiniteLevel.Statement`
and uses its objects, all in one universe `u`: fields `K L` with
`[Algebra K L]`, `f : X ⟶ Spec (CommRingCat.of K)`, a commutative ring `R`,
`geometricScheme f` (`X_L = X ×_{Spec K} Spec L`) and
`geometricProjection f` (`π : X_L ⟶ X`). `ModuleSheaf Y R`,
`inverseImage g R` and `cohomology Y R q` are as in
`Langlands.Geometry.EtaleDerivedSections` and
`Langlands.Geometry.EtaleInverseImage`: sheaves of `R`-modules on Mathlib's
small étale site, the inverse image (left adjoint of the direct image), and
the `q`-th right derived functor of global sections, computed with
injective resolutions (no derived category is involved).

## The proposition

```lean
def BaseChangeInjectiveAcyclicStatement [Algebra.IsSeparable K L]
    [QuasiCompact f] [QuasiSeparated f] : Prop :=
  ∀ (I : ModuleSheaf X R), Injective I → ∀ q : ℕ,
    IsZero ((cohomology (geometricScheme (L := L) f) R (q + 1)).obj
      ((inverseImage (geometricProjection (L := L) f) R).obj I))
```

In words: for a separable algebraic extension `L / K`, a quasi-compact
quasi-separated `f` and an injective object `I` of `ModuleSheaf X R`,
`H^{q+1}(X_L, π^* I) = 0` for every `q : ℕ`.

## Source and derivation

SGA 4 Tome 2 (Lecture Notes in Mathematics 270), Exposé VII, in the
registered scan `sga4-1972-tome2-verdier-v-original-scan`:
*Théorème 5.7* (printed p.361, PDF p.363) and *Corollaire 5.8* (printed
p.362, PDF p.364), quoted in the Markdown of
`Langlands.Cohomology.EtaleBaseChangeFiniteLevel.SectionsStatement`.

The proposition is derived as follows. Apply Corollaire 5.8, as in the
Markdown of `Langlands.Cohomology.EtaleBaseChangeFiniteLevel.Statement`,
with `F_{i₀} = I`: every class of `H^{q+1}(X_L, π^* I)` is the image of a
class of `H^{q+1}(X_E, u_E^* I)` for some intermediate field `E` finite over
`K`, where `u_E : X_E ⟶ X` is the projection. Since `E / K` is finite
separable, `Spec E ⟶ Spec K` is étale, hence so is its base change `u_E`.
Inverse image along an étale morphism preserves injective sheaves of
modules (it is restriction to an object of the étale site, which has an
exact left adjoint, extension by zero); in the Library this is the instance
`Langlands.Geometry.EtaleDerivedGlobalPullback.inverseImage_etale_preservesInjectives`
(module `Langlands.Geometry.EtaleRestrictionSectionComparison`).
So `u_E^* I` is injective, `H^{q+1}(X_E, u_E^* I) = 0`, and every class of
`H^{q+1}(X_L, π^* I)` is zero.

Only the surjectivity half of 5.8 is used. Separability is used for the
étaleness of `u_E`.

## Registered source

| Source ID | Locations |
| --- | --- |
| `sga4-1972-tome2-verdier-v-original-scan` | Exposé VII: Théorème 5.7 (printed p.361, PDF p.363), Corollaire 5.8 (printed p.362, PDF p.364) |

## Checks

`lean_check` of the module compiles it without errors and reports that
`BaseChangeInjectiveAcyclicStatement` returns `Prop`.
