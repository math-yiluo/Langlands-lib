# The Galois module of the sheaf associated with a representation of a Galois group

## Setting

Let `c` be a Galois cover `π : P ⟶ V` with finite group `P` (weil-conjectures'
`AlgebraicGeometry.Scheme.GaloisCover`), `Λ` a commutative ring, `N` a `Λ`-linear representation
of `P` with finite underlying set, `K` a field, `Ω` a separably closed field extension of `K` and
`η : Spec K ⟶ V`. weil-conjectures' Galois point `galoisPoint K Ω` is the point of the small
étale site of `Spec K` given by `Spec Ω ⟶ Spec K` (in the universe-lifted form), and
`galoisPointAct K Ω` is the action of `Gal(Ω/K)` on it by transport of structure. For an étale
sheaf of `Λ`-modules on `Spec K`, `Langlands.Sheaf.PointActionModules.fiberRepresentation` makes
its fibre at the Galois point a representation of `Gal(Ω/K)`.

The module identifies this representation, for the pullback along `η` of the associated module
sheaf `(c.associatedModuleFunctorOver Λ).obj N`, with `N`, given a point of `P` above
`Spec Ω ⟶ Spec K ⟶ V`. It builds on the evaluation of germs of the module
`Langlands.AlgebraicGeometry.GaloisCoverModuleFiber`.

## Germs of pulled-back sections

**`AlgebraicGeometry.Etale.toPresheafFiber_upperStarCompSheafFiberIso_hom_app`.** Let
`f : Y ⟶ X` be a morphism of schemes, `y : Spec Ω ⟶ Y` a geometric point and `G` an étale sheaf
on `X` with values in a Grothendieck abelian category. weil-conjectures' identification
`Etale.upperStarCompSheafFiberIso : (f^* G)_y ≅ G_{y ≫ f}` sends the germ at
`(U ×_X Y, (ū, y))` of the image of a section `a ∈ G(U)` under the unit of the adjunction
`f^* ⊣ f_*` to the germ of `a` at `(U, ū)`. The proof unfolds the identification into its three
steps (the comparison of fibres of a sheafified pullback, the fibre of a comap point, and the
naturality of germs) and uses the uniqueness of left adjoints to compare the units of the two
descriptions of `f^*`.

## The generic fibre

- `genericFiberIso`: the fibre at the Galois point of `η^*` of the associated sheaf is the fibre
  at `Spec Ω ⟶ Spec K ⟶ V` of the presheaf of equivariant sections. It composes the comparison
  of the lifted and unlifted fibre functors (weil-conjectures' `uliftSheafFiberIso`),
  `Etale.upperStarCompSheafFiberIso` for `η`, and the inverse of the isomorphism on fibres
  induced by sheafification.
- `toPresheafFiber_genericFiberIso_hom`, `genericFiberIso_hom_apply`: on germs, it sends the germ
  of the pullback of the sheafification of a section `z` over `W` to the germ of `z`, by the
  germ lemma above.
- `genericFiberEquiv`: for `p₀ : Spec Ω ⟶ P` with `p₀ ≫ π = Spec Ω ⟶ Spec K ⟶ V`, the composite
  of `genericFiberIso` with evaluation of germs at `p₀` (`GaloisCover.fiberEvalEquiv`) is a
  `Λ`-linear equivalence with `N`. `genericFiberEquiv_germ`: it sends the germ of the pullback of
  `z` at `(W ×_V Spec K, (w, Spec Ω))` to `z (w, p₀)`.

## The Galois action

**`genericFiberEquiv_fiberRepresentation`.** Let `σ ∈ Gal(Ω/K)` and `γ ∈ P` with
`Spec σ ≫ p₀ = p₀ ≫ γ` (`galoisOverHom σ` is `Spec σ` as a morphism over `Spec K`). Then for
every element `v` of the fibre, `genericFiberEquiv (σ · v) = ρ(γ⁻¹) (genericFiberEquiv v)`.

Proof: every element of the fibre at `Spec Ω ⟶ Spec K ⟶ V` is a germ of some section `z` at
some `(W, w)` (`toPresheafFiber_jointly_surjective`), so `v` is the germ of the pullback of `z`.
By `fiberRepresentation_toPresheafFiber`, `σ` sends it to the germ at the point moved by `σ`,
which corresponds to `w' = Spec σ ≫ w`. Both sides are then evaluations of `z`, at `(w', p₀)`
and `(w, p₀)`, and `GaloisCover.sectionEval_comp` relates them.

## Implementation notes

The file sets `backward.isDefEq.respectTransparency false`, which the germ computations with
fibre functors of sheaves of modules need in order to elaborate.
