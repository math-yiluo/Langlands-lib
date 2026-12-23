# Integral split tori of the hyperspecial model over the separable closure

Let `K` be the separable closure of the local field `F` and `O` its valuation ring
`extensionIntegers F K`, the valuation subring of the spectral valuation. The ring `O` is
henselian with separably closed residue field (`sepClosed_henselian`,
`residue_isSepClosed`).

## `exists_integralSplitTorus`

For a local Levi datum `C` whose model `C.B` is hyperspecial and integral (`C.Integral`) and
a test pinning `a` of `C`, the base change `N = C.B.baseChange O K` contains a split torus
`j : splitTorus O I ⟶ N.group` that is a closed subgroup and a fibrewise maximal torus, and an
isomorphism `φ` from the split torus over `K` to the torus of the split pinning `a.p` such
that the generic fibre of `j` is `φ` followed by the inclusion of that torus.

Proof. `C.Integral` provides an integral torus `T` of `C.B`, closed, fibrewise maximal on
the residue fibre, with generic fibre the torus of `C.P`. Its base change to `O` is a torus
over a henselian local ring with separably closed residue field, hence split
(`RelativeTorus.henselianSplitting`); `j` is the base change of the inclusion of `T`
composed with this splitting. Closedness is preserved by base change; fibrewise maximality
follows from maximality on the residue fibre (`isFibrewiseMaximalTorus_baseChange_of_residue`).
The generic fibre of `j` is computed by `IntegralModel.genericSplitTorusHom_baseChange` and
the compatibility `a.commutes` of the test pinning with the torus of `C.P`; this exhibits it
as a morphism `f` followed by the inclusion of the pinning torus. Since the generic fibre of
`j` is a maximal torus of `N`'s generic fibre (`isMaximalTorus_genericSplitTorusHom`) and the
pinning torus is a torus, the maximality clause makes `f` an isomorphism.

## `integers_iff`

An element of `K` has nonnegative normalized valuation
`LocalField.algebraicExtensionAddValuation F K` exactly when it lies in `O`: the normalized
valuation is the negative logarithm of the spectral valuation, so nonnegativity means
spectral value at most one (`logAdditiveValuation_le_iff`).

## `mem_geometricLattice_iff_split`

A vector of the Lie algebra of `C.G` over `K` lies in the geometric lattice of `C` exactly
when its image in the generic Lie algebra of `N` lies in the Lie lattice of `N`. This is
`LocalModel.mem_geometricLattice_iff_baseChange` for the smooth model `C.B`, with
`integers_iff` as the description of `O`.
