# The Cartan subalgebra of a regular chart

Let `F` be a field and `G` an affine group scheme locally of finite type over `Spec F`. For a
point `x` of the Lie algebra `Lie(G)(F)` (the type `Space G`), `Cartan G x` is the kernel of
`ad x = ⁅x, -⁆`. A chart `X : RegularChart x` consists of a maximal torus `X.i : T → G`
representing the scheme-theoretic centralizer `Z_G(x)` of `x`, with `x` regular and lying in the
image of `Lie(T)`.

The module identifies `Cartan G x` with the Lie algebra of the torus of a chart, through the
tangent map of `X.i`, and uses this to show that every isomorphism of the tori of two charts
induces an identification of the centralizers in the sense of `RegularChart.Induces`.

## Declarations

- `lie_eq_zero_of_mem_elementCentralizerLie`: a vector `Y` in the tangent centralizer
  `Lie.elementCentralizerLie G X` (the Lie algebra of `Z_G(X)`) satisfies `⁅X, Y⁆ = 0`.
- `mem_cartan_iff_mem_elementCentralizerLie`: `v ∈ Cartan G x` if and only if `v` lies in the
  tangent centralizer of `x`.
- `RegularChart.isAffineHom`: the torus of a chart is affine over `Spec F`.
- `RegularChart.mem_cartan_iff`: `v ∈ Cartan G x` if and only if `v` is the image of a vector of
  `Lie(T)` under the tangent map of `X.i`.
- `RegularChart.cartanEquiv`, `RegularChart.cartanEquiv_apply`: the linear equivalence
  `Lie(T)(F) ≃ Cartan G x` given by the tangent map of `X.i`.
- `torusGroupIso`: the isomorphism of the underlying group schemes defined by an isomorphism of
  commutative group schemes.
- `RegularChart.exists_induces`: for charts `X` of `x ∈ Lie(G)` and `Z` of `z ∈ Lie(S)` and an
  isomorphism `a : X.T ≅ Z.T`, there is a linear equivalence `e : Cartan G x ≃ Cartan S z` with
  `X.Induces Z a e`.

## Proofs

For `lie_eq_zero_of_mem_elementCentralizerLie`, the Library characterizes membership in the
tangent centralizer by the vanishing of the adjoint differential of `X` at `Y`, computed in the
coordinates `Lie.finiteCoordinates G`
(`Lie.mem_elementCentralizerLie_iff_adjointDifferential_self`). In the same coordinates the
adjoint differential of `X` is the coordinate image of `⁅X, -⁆`
(`Lie.adjointDifferentialLieHom_apply_bracket`). The coordinate map is a linear equivalence and
so is injective, which gives `⁅X, Y⁆ = 0`. The converse inclusion, from `⁅x, v⁆ = 0` to the
tangent centralizer, is the Library lemma `Lie.mem_elementCentralizerLie_of_lie_eq_zero`, and the
two together give `mem_cartan_iff_mem_elementCentralizerLie`.

The torus of a chart is a torus over the field `F` (the first component of `X.maximal`), so it
is connected reductive and in particular affine (`RegularChart.isAffineHom`). Because `X.i` represents the subgroup functor
`Z_G(x)`, the Lie algebra of `Z_G(x)` is the range of the tangent map of `X.i`
(`SubgroupFunctor.lie_eq_range`). With the previous paragraph this gives
`RegularChart.mem_cartan_iff`.

`RegularChart.cartanEquiv` is the tangent map `Lie.targetMapLinear X.i F` with its codomain
restricted to `Cartan G x`. It is injective because `X.i` is a monomorphism of schemes (part of
the representability) and the tangent map of a monomorphism is injective
(`Lie.targetMapLinear_injective`). It is surjective by `RegularChart.mem_cartan_iff`.

For `RegularChart.exists_induces`, take `e` to be the composite of the inverse of
`X.cartanEquiv`, the tangent map of the isomorphism `torusGroupIso a` (`Lie.targetEquiv`), and
`Z.cartanEquiv`. For `v ∈ Cartan G x` the vector `t = X.cartanEquiv⁻¹ v` of `Lie(X.T)` satisfies
both conditions of `RegularChart.Induces`: its image under `X.i` is `v`, and the image of `t`
under `a` followed by `Z.i` is `e v` by construction.
