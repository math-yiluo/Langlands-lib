# Translation-invariant frames carried along an isomorphism over the base

The module `Langlands.AbelianScheme.InvariantFrameTransfer` carries the translation-invariant
global frames of the module `Langlands.AbelianScheme.TranslationFrameInvariance` along an
isomorphism `e : G ≅ Y` of schemes over `S`. For an abelian variety `B` over a field `K` it
produces a finite global frame of the relative differentials of any `K`-scheme `Y` isomorphic
to `B`, fixed by the translations of `B` transported to `Y`. The declarations of the first
part are in the namespace `Langlands.Scheme`, the existence theorem in
`Langlands.AbelianScheme`.

## The frame on `Y`

Let `G` and `Y` be objects of `Over S` and `e : G ≅ Y`.

- `iso_inv_left_w`: `e.inv.left ≫ G.hom = Y.hom ≫ 𝟙 S`, from `Over.w e.inv`.
- `isPullback_iso_inv_left`: the square formed by `e.inv.left`, `Y.hom`, `G.hom` and `𝟙 S`
  is a pullback square, by Mathlib's `IsPullback.of_horiz_isIso`, since both horizontal
  maps are isomorphisms.
- `isoFrame G e E`, for a global frame `E` of `Ω_{G/S}` with finite index type `κ`, is the
  frame `pullbackSquareFrame` of `Ω_{Y/S}` along this square (module
  `Langlands.AlgebraicGeometry.RelativeFormTransport`). Its members are the transports of the
  members of `E` along `e.inv.left` (`globalSectionBasis_pullbackSquareFrame`).

## Invariance

Assume that `G` is a monoid object (`MonObj G`) and that `G.hom` is smooth, proper and
geometrically connected.

`formTransport_isoFrame_mul` is the statement of `formTransport_globalSectionBasis_mul`
carried to `Y`. Take morphisms of schemes `fX : X ⟶ T` and `tS : T ⟶ S`, a family of points
`s : T ⟶ G.left` with `s ≫ G.hom = tS`, and `y : X ⟶ Y.left` with `y ≫ Y.hom = fX ≫ tS`.
The composite `pullback.lift (fX ≫ s) (y ≫ e.inv.left) _ ≫ monoidMul G ≫ e.hom.left` is
`ξ ↦ e(s(fX ξ) · e⁻¹(y ξ))`. On every open `V` of `X` and for every `k : κ`, transporting
`globalSectionBasis (isoFrame G e E) ⊤ k` along this map over `tS` gives the same form as
transporting it along `y` over `tS`.

The proof replaces the frame member by its transport along `e.inv.left` and combines the two
transports with `formTransport_comp` on each side. It cancels `e.hom.left ≫ e.inv.left` with
`e.hom_inv_id` (through `formTransport_congr`) and applies
`formTransport_globalSectionBasis_mul` to `y ≫ e.inv.left`.

`formTransport_isoFrame_lift_mul` is the same statement for morphisms of `Over S`. Take
`f : P ⟶ T`, `a : T ⟶ G` and `ξ : P ⟶ Y`. Transport along
`(lift (f ≫ a) (ξ ≫ e.inv) ≫ μ[G] ≫ e.hom).left` over `T.hom` agrees with transport along
`ξ.left` over `T.hom`. Here `lift` is the pairing of the cartesian monoidal structure of
`Over S` given by fibre products. Its underlying morphism of schemes is by definition the
composite in `formTransport_isoFrame_mul` with `fX = f.left`, `tS = T.hom`, `s = a.left` and
`y = ξ.left`, so the proof applies that theorem.

## Abelian varieties

`exists_translationInvariantFrame_of_iso` applies this to an abelian variety `B` over a
field `K` and an isomorphism `e : B.X ≅ Y` in `Over (Spec K)`. It states that there are a
finite type `κ` and a global frame `E'` of `Ω_{Y/K}` indexed by `κ` satisfying both forms
of the invariance, the one for morphisms of schemes and the one for morphisms of
`Over (Spec K)`. The frame is `isoFrame B.X e E`, where `E` is the finite global frame of
`Ω_{B/K}` given by `Langlands.AbelianScheme.exists_finiteFreeRelativeDifferentials` (the
field `K` is a local ring). The `Over` form is the shape of the translation morphism in the
hypothesis of `Langlands.AbelianScheme.OmegaMinimalOpenStatement`, with `Y` the generic fibre
of the model.

## Provenance

The module is an internal derivation from the modules
`Langlands.AlgebraicGeometry.RelativeFormTransport` and
`Langlands.AbelianScheme.TranslationFrameInvariance`, together with the theorem
`exists_finiteFreeRelativeDifferentials`. For abelian varieties it is the translation
invariance of global differential forms. The page of the module
`Langlands.AbelianScheme.OmegaMinimalOpenStatement` explains how Bosch, Lütkebohmert and
Raynaud, *Néron Models* (1990), §4.3, use it.
