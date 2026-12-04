# Scalar extension of finite étale monodromy

Throughout, `X` is a scheme, `Ω` a separably closed field and
`t : Spec Ω ⟶ X` a geometric point. The fibre functor `fiber t` on finite
étale `X`-schemes carries an action of a group `π` that is natural in the
finite étale scheme (`PreGaloisCategory.IsNaturalSMul`). For a finite locally
constant étale sheaf `F`, `galoisRep t π` is the action of `π` on the stalk
of `F` at `t`, `Scheme.IsFiniteLocallyConstantSheaf.galoisRep` of the
weil-conjectures module
`WeilConjectures.EtaleCohomology.Purity.RealSheaves.LocalSystems`, defined
through the stalk equivalence with the fibre of the representing finite étale
scheme.

## Germs from finite étale schemes

Let `K` be a finite commutative ring and `F` a finite locally constant étale
sheaf of `K`-modules.

- `exists_germ_finiteEtale`: every element `v` of the stalk of `F` at `t` is
  the germ at some point `w` of the fibre of a finite étale `X`-scheme `P` of
  a section `s` of `F` over `P`. The scheme `P` is the finite étale scheme
  representing the underlying finite locally constant sheaf of sets of `F`
  (the equivalence `equivalenceFiniteLocallyConstant X`), the point `w`
  corresponds to `v` under the stalk equivalences, and `s` is the section
  given by the identity of `P` under the counit of that equivalence.
- `galoisRep_germ_finiteEtale`: for `g : π`, the action of `g` on the germ of
  `s` at `w` is the germ of the same section `s` at `g • w`. The proof sends
  `s` to a morphism from `P` to the representing scheme and uses the
  naturality of the action on the fibre functor along it.

## Extension of scalars along a map of finite fields

Let `φ : K →+* L` be a ring homomorphism of finite fields and `F` a finite
locally constant étale sheaf of `K`-modules, with étale scalar extension
`etaleSheafExtendScalars φ X`. The stalk of the extended sheaf at `t` is
identified with `L ⊗[K]` of the stalk of `F`, by commuting the stalk functor
with sheafification and with the left adjoint `ModuleCat.extendScalars φ`.
Under this identification the germ of the sheafified section `1 ⊗ s` is
`1 ⊗` the germ of `s`.

- `exists_basis_galoisRep_scalarExtension`: for a basis `b` of the stalk of
  `F` indexed by `Fin n`, the extended sheaf is again finite locally
  constant and there is a basis `b₁` of its stalk (the base change of `b`
  transported by the stalk identification) such that for every `g : π` the
  matrix of `g` in `b₁` is the matrix of `g` in `b` with `φ` applied to each
  entry. The proof writes each stalk element as a finite étale germ and
  combines the two germ formulas above with the germ formula for scalar
  extension.

## Identification by monodromy matrices

Assume in addition that `X` is connected, that `π` is a compact topological
group and that `fiber t` with this action is a fundamental group
(`PreGaloisCategory.IsFundamentalGroup`). Let `K` be a finite field.

- `iso_of_galoisRep_matrices_eq`: if two finite locally constant étale
  sheaves `F` and `G` of `K`-modules have stalk bases `b` and `b'` indexed by
  `Fin n` in which every `g : π` has the same matrix, then `F ≅ G`. The
  linear isomorphism of stalks matching `b` with `b'` intertwines the two
  actions, so it is an isomorphism of representations; full faithfulness of
  the stalk representation functor `Scheme.galoisRepFunctor` on finite
  locally constant sheaves lifts it to an isomorphism of sheaves.
