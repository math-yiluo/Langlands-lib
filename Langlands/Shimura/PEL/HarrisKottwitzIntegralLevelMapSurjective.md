# Surjective level maps of the integral Harris moduli schemes

For an arrow `f : U ⟶ W` of tame levels, given by an element `g` of the tame group with
`g⁻¹ U g ⊆ W`, translation of right orbits sends the `U`-orbit of a function `η` to the
`W`-orbit of `x ↦ η (x g)`. It is surjective: the `W`-orbit of `η` is the image of the
`U`-orbit of `x ↦ η (x g⁻¹)`. `RightOrbit.translate_surjective` proves this for right
orbits of any group action, and `TameOrbit.translate_surjective` for the orbits of tame
level structures on Tate modules.

Consequently, at every geometric point the set `TameRefinementFibre η f a` of fine orbits
over the given coarse orbit is nonempty (instance `TameRefinementFibre.nonempty`). A
`TameRefinementCover` identifies the geometric fibres of its finite étale cover with these
sets. Every point `t` of the base is the image of the geometric point at an algebraic
closure of its residue field (`HarrisGeometricPoint.ofResidue`), and the fibre over it is
nonempty, so the cover is surjective (`TameRefinementCover.surjective_cover`).

`integralLevelMap_surjective` proves that for every arrow `f : U ⟶ W` of tame levels and all
representing schemes `RU` at `U` and `RW` at `W`, the level map
`(RU.levelMap f RW).hom.left` is surjective. No smallness hypothesis on the levels is used.
Fix a connected component `S` of the coarse representing scheme and a representative of its
universal coarse class, and let `Z → S` be the refinement cover of `TameRefinementCover.ofLevel`.
Over `Z`, the refinements given by the identity lift form a fine class. Its representing
morphism `Z → RU` composed with the level map equals `Z → S → RW`, because the translate of
that class is the restriction of the coarse class. Hence `Z → S` factors through the pullback
`B → S` of the level map to `S`. Since `Z → S` is surjective, so is `B → S`. Surjectivity is
local on the target, and the connected components of the locally Noetherian scheme `RW` form
an open cover, so the level map is surjective.

The comparison lemmas for the representing isomorphisms (`liftClass_translate`,
`represents_component`, `represents_levelMap`) are private copies of the ones the module
`HarrisKottwitzIntegralLevelMapFiniteEtaleProof` uses for `integralLevelMapFiniteEtale`.
Together with that theorem, the level maps between representing schemes at sufficiently
small tame levels are finite étale surjections, as in
[Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5 (1992), §6, p. 392](https://doi.org/10.1090/S0894-0347-1992-1124982-1).
