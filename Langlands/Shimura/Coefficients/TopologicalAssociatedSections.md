# Sections of associated sheaves on local homeomorphisms

Let `X` be a topological space and `J = topology X` the Grothendieck topology
on the category `X.LocalHomeomorphOver` of local homeomorphisms over `X`
(module `Langlands.Topology.LocalHomeomorphSite`). Let `Y` be an object with
an action of a group `G`, `M` an `R`-module with a `G`-action, and `U` a test
object. The associated sheaf `associated J Y F` of the module `Langlands.Shimura.Coefficients.Associated`
is the limit of the `G`-diagram `invariantDiagram J Y` applied to the sheaf
`F` of locally constant functions with values in `M`, with the induced
action. Its sections over `U` are thus invariant sections of `F` over
`Y.V ⨯ U`. This module expresses them as equivariant locally constant
functions.

## Equivariant functions

`productDeckPoint Y U g` is the map on the domain of `Y.V ⨯ U` induced by the
action of `g` on `Y` and the identity of `U`; `productDeckPoint_one` and
`productDeckPoint_mul` show that it is an action.
`topologicalAssociatedSections R Y M U` is the submodule of locally constant
functions `t` from the domain of `Y.V ⨯ U` to `M` with
`t (productDeckPoint Y U g x) = g • t x` for all `g` and `x`.

## The comparison of limits

Evaluation at `U` preserves limits of shape `SingleObj G`. After evaluation
the diagram acts on `LocallyConstant (Y.V ⨯ U).left M` by
`t ↦ g • t ∘ productDeckPoint Y U g⁻¹`. The submodule of equivariant
functions with its inclusion is a limit cone: the invariance of the leg of a
cone is the equivariance equation, and every other cone factors uniquely
through the submodule.

`topologicalAssociatedSectionsIso R Y M U` is the resulting isomorphism from
the sections of `associated J Y F` over `U` to
`topologicalAssociatedSections R Y M U`.
`topologicalAssociatedSectionsIso_hom_subtype` identifies its composite with
the inclusion of the submodule with the component of `inclusion J Y F` at
`U`. `constantTopologicalAssociatedSectionsIso` gives the same description of
the sections of `(constantAssociatedFunctor J Y).obj M`, built from the
constant sheaf. It transports along the isomorphism
`constantSheafLocallyConstantIso X R` of
`Langlands.Topology.LocalHomeomorphLocallyConstant`.

## Naturality

`constantAssociatedSectionFunction R Y M U s` is the locally constant function
attached to a section `s` of the constant-associated sheaf.

- `constantAssociatedSectionFunction_restrict`: restriction along `b : U' ⟶ U`
  composes the function with the map induced by `b` on `Y.V ⨯ U'`.
- `constantAssociatedSectionFunction_map`: a morphism `c : M ⟶ N` of
  coefficient actions is applied to the values.
- `constantAssociatedSectionFunction_crossCover`: for a group homomorphism
  `φ : H →* G`, a map `b` from an `H`-object `Y'` to the restriction of `Y`, and
  a coefficient morphism `c`, the cross-cover map `constantCrossCoverMap J φ b c`
  composes the function with the map induced by `b` on `Y'.V ⨯ U` and applies
  `c` to the values.

These follow from the naturality of the inclusion of invariants
(`inclusion_natural`, `crossCoverMap_inclusion`) and of the constant to
locally constant comparison.
