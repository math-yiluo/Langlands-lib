# Singular cochains of a contractible space: proof

`contractibleSingularCochain` proves `ContractibleSingularCochainStatement`: on a contractible
space `Y`, the augmentation `spaceAugmentation R M Y : M[0] ⟶ complex R M Y` by the constant
functions is a quasi-isomorphism. The proof has three parts.

## Homotopy invariance

`opSimplicial R M A` is the simplicial object in `(ModuleCat R)ᵒᵖ` obtained from a simplicial set
`A` by taking `M`-valued functions degreewise. `opComplex R M Y` is Mathlib's alternating face
complex of `opSimplicial` of the singular simplicial set of `Y`, a chain complex in the opposite
category. `complexIsoUnop` identifies `complex R M Y` with its unopposite. The components are
identities, and the differentials agree by Mathlib's
`AlgebraicTopology.AlternatingCofaceMapComplex.d_eq_unop_d`.

`homotopyMap` turns a homotopy `H` between continuous maps `f g : Y ⟶ Y'` into a homotopy between
the induced maps `complex R M Y' ⟶ complex R M Y`. Mathlib's `TopCat.Homotopy.toSSet` and
`SSet.Homotopy.toSimplicialObjectHomotopy` give a combinatorial simplicial homotopy between the
maps of singular simplicial sets. Whiskering it with the functor of `M`-valued functions into
`(ModuleCat R)ᵒᵖ` and applying `SimplicialObject.Homotopy.toChainHomotopy` gives a chain homotopy
in the opposite category. `Homotopy.unop` and `complexIsoUnop` transport it to the cochain
complexes. This is the cochain form of the homotopy invariance of singular homology,
`TopCat.Homotopy.singularChainComplexFunctorObjMap` in Mathlib.

## The one-point space

For `point = TopCat.of PUnit` every type of singular simplices is a subsingleton and nonempty.
`complex_d_apply` gives the differential explicitly:
`(dφ)(σ) = ∑ᵢ (-1)ⁱ φ(δᵢ σ)`. For the point all faces coincide, so `point_d_apply` gives
`(dφ)(σ) = c • φ(τ)` with `c = 0` when `n` is even and `c = 1` when `n` is odd
(Mathlib's `Fin.sum_neg_one_pow`). `point_quasiIso` then checks the quasi-isomorphism degree by
degree:

- in degree `0`, via `CochainComplex.quasiIsoAt₀_iff` and `ShortComplex.quasiIso_iff_of_zeros`:
  every `0`-cochain is constant and the constants map injectively;
- in degree `n + 1`, via exactness: if `n` is even, the differential out of degree `n + 1` is
  injective, so a cocycle is zero; if `n` is odd, the differential into degree `n + 1` is
  bijective, and the constant cochain with the cocycle's value is a preimage.

## Contractible spaces

Mathlib's `id_nullhomotopic` gives a point `y₀` and a homotopy from the identity of `Y` to the
constant map at `y₀`. With `p : Y ⟶ point` and `s : point ⟶ Y` the constant maps, `s ≫ p` is the
identity of the point, and `p ≫ s` is the constant map, homotopic to the identity. So the induced
maps form a homotopy equivalence between `complex R M point` and `complex R M Y`. The
augmentation of `Y` is the augmentation of the point followed by this homotopy equivalence, so it
is a quasi-isomorphism by `point_quasiIso` and Mathlib's `HomotopyEquiv.quasiIso_hom`.
