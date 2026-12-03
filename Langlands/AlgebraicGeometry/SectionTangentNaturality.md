# Naturality of tangent modules at sections and stalk point derivations

Let `S` be a scheme, `f : X ⟶ Y` a morphism of schemes over `S`, and
`eX`, `eY` sections of `X` and `Y` with `eX ≫ f = eY`.

`Langlands.Scheme.SectionPoint.sectionCotangentMap f eX eY w` defines the
cotangent map `eY^* Ω_{Y/S} ⟶ eX^* Ω_{X/S}`. It composes the pullback
comparison `eY^* ≅ eX^* f^*` from Mathlib's `pullbackCongr` and `pullbackComp`
with the pullback along `eX` of the relative differentials map. For group
schemes and identity sections this is the formula defining
`GroupScheme.cotangentMap`.

- `homEquiv_pullbackComp_inv` computes the adjoint of
  `(pullbackComp g f).inv.app M ≫ ψ` for `g : T ⟶ X` and `f : X ⟶ Y`. It is
  the iterated adjoint of
  `ψ` followed by `pushforwardComp`. It follows from Mathlib's
  `conjugateEquiv_pullbackComp_inv` and `unit_conjugateEquiv`.
- `localHomTopEquiv_dualMap` identifies the effect of `Modules.dualMap φ` on
  global sections with precomposition by `φ`, using `Modules.dualMap_app`.
- `tangentAdjoint_dualMap` computes, for `eY = eX ≫ f`, the adjoint
  morphism `Ω_{Y/S} ⟶ (eX ≫ f)_* O_S` attached to the image of a tangent section
  under the dual cotangent map. It composes the adjoint of the relative
  differentials map with the pushforward of the morphism attached to the
  original section and the pushforward comparison.
  The lemma `tangentEval_dualMap` evaluates this on `d b` and obtains the
  value of the original section on `d (f^* b)`, using
  `relativeDifferentialsMap_adjoint_app`.
- `Picard.tangentSpaceAtPointDerivationEquiv_dualMap` takes the base to be the
  spectrum of a field. The derivation attached to the image tangent vector
  sends the germ of `b` to the value of the original derivation on the germ
  of `f^* b`. This computes precomposition of stalk derivations with the
  stalk map on germ representatives.

This is an internal construction from the Library's tangent modules at sections
(`tangentAdjoint`, `tangentEval`, `tangentSpaceAtPointDerivationEquiv`) and
Mathlib's adjunctions for pullback and pushforward of module sheaves.
