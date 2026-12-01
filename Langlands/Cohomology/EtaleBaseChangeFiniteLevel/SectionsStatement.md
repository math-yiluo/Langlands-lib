# Global sections of a separable algebraic base change come from finite level

The module `Langlands.Cohomology.EtaleBaseChangeFiniteLevel.SectionsStatement`
states one proposition, `BaseChangeSectionsFiniteLevelStatement`: a global
section of `π^* B` on `X_L` that is killed by `π^* φ`, for a morphism of
sheaves `φ : B ⟶ C` on `X`, comes from a global section of `u_E^* B` on
`X_E` killed by `u_E^* φ`, for some intermediate field `E` finite over `K`.
It is the degree-zero case of SGA 4, Exposé VII, Corollaire 5.8, in a form
that keeps track of a sheaf map. The module states the proposition and does
not prove it.

## Objects

The namespace is `Langlands.Cohomology.EtaleBaseChangeFiniteLevel`; the
module imports `Langlands.Cohomology.EtaleBaseChangeFiniteLevel.Statement`
and uses its objects, all in one universe `u`:

- `K L : Type u` fields with `[Algebra K L]`, `X : Scheme.{u}`,
  `f : X ⟶ Spec (CommRingCat.of K)` and a commutative ring `R : Type u`.
- `geometricScheme f` is `X_L = X ×_{Spec K} Spec L` with first projection
  `geometricProjection f`, `π : X_L ⟶ X`; for `E : IntermediateField K L`,
  `levelScheme f E` is `X_E = X ×_{Spec K} Spec E` with first projection
  `levelProjection f E`, `u_E : X_E ⟶ X`, and `levelMap f E` is the
  comparison map `p_E : X_L ⟶ X_E` (identity on `X`, `Spec L ⟶ Spec E` on
  the second factor).
- `levelCoefficientIso f R E B : p_E^* u_E^* B ≅ π^* B` is the canonical
  isomorphism built from the composition isomorphism of inverse images and
  `p_E ≫ u_E = π`.
- `ModuleSheaf Y R` is the category of sheaves of `R`-modules on Mathlib's
  small étale site of `Y`, `inverseImage g R` the inverse image along `g`
  (left adjoint of the direct image), and `sections Y R` the global-section
  functor `ModuleSheaf Y R ⥤ ModuleCat R`
  (`Langlands.Geometry.EtaleDerivedSections`).
- `sectionsPullbackWithCoefficients g R α`
  (`Langlands.Geometry.EtaleGeometricCoefficientPullback`), for `g : Z ⟶ Y`
  and `α : g^* F ⟶ G`, is the map `Γ(Y, F) ⟶ Γ(Z, G)` given by the
  section pullback `sectionsPullback g R` (from the unit of the
  inverse-image/direct-image adjunction) followed by `Γ(Z, α)`.

## The proposition

```lean
def BaseChangeSectionsFiniteLevelStatement [Algebra.IsSeparable K L]
    [QuasiCompact f] [QuasiSeparated f] : Prop :=
  ∀ {B C : ModuleSheaf X R} (φ : B ⟶ C)
    (s : (sections (geometricScheme (L := L) f) R).obj
      ((inverseImage (geometricProjection (L := L) f) R).obj B)),
    ((sections (geometricScheme (L := L) f) R).map
      ((inverseImage (geometricProjection (L := L) f) R).map φ)).hom s = 0 →
    ∃ (E : IntermediateField K L), FiniteDimensional K E ∧
      ∃ sE : (sections (levelScheme f E) R).obj
          ((inverseImage (levelProjection f E) R).obj B),
        (sectionsPullbackWithCoefficients (levelMap f E) R
          (levelCoefficientIso f R E B).hom).hom sE = s ∧
        ((sections (levelScheme f E) R).map
          ((inverseImage (levelProjection f E) R).map φ)).hom sE = 0
```

In words: let `L / K` be separable algebraic and `f` quasi-compact and
quasi-separated. Let `φ : B ⟶ C` be a morphism of sheaves of `R`-modules on
the small étale site of `X` and `s ∈ Γ(X_L, π^* B)` with
`(π^* φ)(s) = 0`. Then there are an intermediate field `E` with
`[E : K] < ∞` and `s_E ∈ Γ(X_E, u_E^* B)` such that `(u_E^* φ)(s_E) = 0`
and `s` is the image of `s_E` under pullback along `p_E` followed by
`p_E^* u_E^* B ≅ π^* B`.

## Source and derivation

SGA 4 Tome 2 (Lecture Notes in Mathematics 270), Exposé VII, in the
registered scan `sga4-1972-tome2-verdier-v-original-scan`:
*Théorème 5.7* (printed p.361, PDF p.363) and *Corollaire 5.8* (printed
p.362, PDF p.364): for a projective system `(X_i)` of quasi-compact
quasi-separated schemes with affine transition morphisms and limit `X`, an
abelian sheaf `F_{i₀}` on `X_{i₀}`, `F_i = u_{i₀ i}^* F_{i₀}` and
`F_∞ = u_{i₀}^* F_{i₀}`, the canonical maps
`colim_i H^n(X_i, F_i) ⟶ H^n(X, F_∞)` are isomorphisms.

The proposition is derived from the case `n = 0`, applied as in the Markdown
of `Langlands.Cohomology.EtaleBaseChangeFiniteLevel.Statement` (index set the
intermediate fields `E` finite over `K`, filtered by inclusion; `X_L` is the
limit of the `X_E`; `i₀ = K`, `F_{i₀} = A`), to `B` and to `C`:

1. By surjectivity of `colim_E Γ(X_E, u_E^* B) ⟶ Γ(X_L, π^* B)`, `s` is the
   image of some `t ∈ Γ(X_E, u_E^* B)`.
2. The canonical maps of 5.8 are natural in the coefficient sheaf, so
   `(u_E^* φ)(t) ∈ Γ(X_E, u_E^* C)` maps to `(π^* φ)(s) = 0` in
   `Γ(X_L, π^* C)`. By injectivity of
   `colim_E Γ(X_E, u_E^* C) ⟶ Γ(X_L, π^* C)` (a filtered colimit of
   modules), its image in `Γ(X_{E'}, u_{E'}^* C)` is zero for some
   `E' ⊇ E` finite over `K`.
3. The image `s_{E'}` of `t` in `Γ(X_{E'}, u_{E'}^* B)` then satisfies
   `(u_{E'}^* φ)(s_{E'}) = 0`, again by naturality, and maps to `s`.

The identification of Mathlib's small étale site, of sheaves of
`R`-modules and of the Lean inverse image with the objects of SGA 4 is the
one explained in the Markdown of
`Langlands.Cohomology.EtaleBaseChangeFiniteLevel.Statement`. In degree zero
the canonical map of 5.8 at level `E` is the section pullback along `p_E`
followed by the coefficient isomorphism, which is the Lean
`sectionsPullbackWithCoefficients (levelMap f E) R (levelCoefficientIso f R E B).hom`.

Separability of `L / K` is not needed for this degree-zero statement; it is
assumed so that the hypotheses agree with those of
`BaseChangeCohomologyFiniteLevelStatement`.

## Registered source

| Source ID | Locations |
| --- | --- |
| `sga4-1972-tome2-verdier-v-original-scan` | Exposé VII: Théorème 5.7 (printed p.361, PDF p.363), Corollaire 5.8 (printed p.362, PDF p.364) |

## Checks

`lean_check` of the module compiles it without errors and reports that
`BaseChangeSectionsFiniteLevelStatement` returns `Prop`.
