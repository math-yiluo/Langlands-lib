# Global frames of relative differentials of a monoid scheme are translation invariant

The module `Langlands.AbelianScheme.TranslationFrameInvariance` specializes the invariance of
global frames under unital families (module `Langlands.AlgebraicGeometry.GlobalFrameInvariance`)
to left translations of a monoid object `G` of `Over S`. All declarations are in the namespace
`Langlands.Scheme`. The cartesian monoidal structure on `Over S` is Mathlib's, given by fibre
products, so `(G ⊗ G).left` is the scheme `pullback G.hom G.hom`.

## Definitions

- `monoidMul G : pullback G.hom G.hom ⟶ G.left` is the underlying morphism of schemes
  `μ[G].left` of the multiplication.
- `monoidOne G : S ⟶ G.left` is the underlying morphism `η[G].left` of the unit, and
  `monoidOne_w` states that it is a section of `G.hom`.
- `leftTranslationFamily G : pullback G.hom G.hom ⟶ G.left` is the underlying morphism of
  `lift (snd G G) (fst G G) ≫ μ[G]`, that is, `(x, b) ↦ b · x`. It is a family of
  endomorphisms of `G` parametrized by the second factor.

## Lemmas

- `leftTranslationFamily_w`: `leftTranslationFamily G ≫ G.hom = pullback.snd G.hom G.hom ≫ G.hom`.
  It is the compatibility of the morphism of `Over S` with the structure maps, together with
  `pullback.condition`.
- `unitFibreInclusion_leftTranslationFamily`: composing `unitFibreInclusion G.hom (monoidOne G) _`,
  the map `x ↦ (x, 1)`, with the family gives the identity of `G.left`. The inclusion is the
  underlying morphism of `lift (𝟙 G) (toUnit G ≫ η[G])` by definition, and the composite is
  `lift (toUnit G ≫ η[G]) (𝟙 G) ≫ μ[G] = 𝟙 G`, Mathlib's left unit law
  `MonObj.lift_comp_one_left`.

## Translation invariance

Assume moreover that `G.hom` is smooth, proper and geometrically connected (instance
arguments), and let `E` be a global frame of `Ω_{G/S}` with finite index type `κ`.
`formTransport_globalSectionBasis_mul` considers morphisms `fX : X ⟶ T`, `tS : T ⟶ S`, a family
of points `s : T ⟶ G.left` with `s ≫ G.hom = tS`, and `x : X ⟶ G.left` with
`x ≫ G.hom = fX ≫ tS`. The composite `pullback.lift (fX ≫ s) x _ ≫ monoidMul G` is the map
`X ⟶ G`, `ξ ↦ s(fX ξ) · x ξ`. The theorem states that on every open `V` of `X`, and for every
`i : κ`, transporting `globalSectionBasis E ⊤ i` along this map over `tS` gives the same form as
transporting it along `x` over `tS`. Relative forms on `X` are taken relative to `fX`.

The proof writes the map as `L ≫ leftTranslationFamily G` with
`L = pullback.lift x (fX ≫ s) _`, checked on the two projections of the fibre product. It
applies `formTransport_congr` and `formTransport_globalSectionBasis_translate` with
`leftTranslationFamily_w` and `unitFibreInclusion_leftTranslationFamily`, then identifies
`L ≫ pullback.fst G.hom G.hom` with `x`.

## Provenance

The module is an internal derivation from the module
`Langlands.AlgebraicGeometry.GlobalFrameInvariance` and Mathlib's cartesian monoidal structure on
`Over S` and its monoid objects (`Mathlib.CategoryTheory.Monoidal.Cartesian.Mon`). For an
abelian variety `B` over a field `K`, with `G = B.X` and `S = Spec K`, it is the translation
invariance of the global frames of `Ω_{B/K}`. The page of the module
`Langlands.AbelianScheme.OmegaMinimalOpenStatement` explains how Bosch, Lütkebohmert and Raynaud,
*Néron Models* (1990), §4.3, use a translation-invariant differential form. No commutativity of
`G` is used.
