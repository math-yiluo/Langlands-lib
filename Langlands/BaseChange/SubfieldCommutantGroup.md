# The group of `E`-linear elements of `GL_n(F)`

`Langlands.BaseChange.SubfieldCommutantGroup` proves
`subfieldCommutantGroup : SubfieldCommutantGroupStatement`, together with the lemmas it
collects.

## Setting

A field `E` acts `F`-linearly on `F^n` (`[Module E (Fin n → F)]`,
`[IsScalarTower F E (Fin n → F)]`), and `subfieldUnits F E (F^n) δ` is multiplication by
`δ ∈ E^×`. The module defines `subfieldCommutant F E n`, the subgroup `G'` of `GL_n(F)` of
matrices commuting with every `δ ∈ E^×`, that is, of `E`-linear automorphisms of `F^n`. It is
the centralizer of the image of `E^×` (Mathlib's `Subgroup.centralizer`). Centralizers in
`GL_n(F)` are the Library's `twistedCentralizer (MonoidHom.id (GL (Fin n) F)) γ`.

## Statement

`SubfieldCommutantGroupStatement` (universes of `F` and `E`) is the conjunction of the
following.

1. Let `F` be a Hausdorff topological field. Then `G'` is closed in `GL_n(F)`
   (`isClosed_subfieldCommutant`). If `γ ∈ G'` has separable characteristic polynomial, its
   centralizer in `GL_n(F)` lies in `G'` (`mem_subfieldCommutant_of_mem_twistedCentralizer`).
2. Let `E/F` be a finite extension and `n' = dim_E F^n`. Then `[E : F] n' = n`
   (`finrank_mul_finrank_subfield`), and there is a group isomorphism `θ : G' ≃* GL_{n'}(E)`
   such that `det_F g = N_{E/F}(det_E(θ g))` for every `g ∈ G'`
   (`exists_mulEquiv_generalLinear`). Here `det_F` is the determinant of `GL_n(F)`, `det_E` that
   of `GL_{n'}(E)`, and `N_{E/F}` is `Algebra.norm F`, applied to units.

The module also proves the following:

- `mem_subfieldCommutant_iff` (membership is commuting with every `subfieldUnits F E (F^n) x`)
  and `ofLinearEquiv_mem_subfieldCommutant` (an `E`-linear automorphism of `F^n`, as a matrix,
  lies in `G'`);
- the definitions `subfieldLinearMap g`, an element `g ∈ G'` as an `E`-linear endomorphism of
  `F^n`, and `subfieldCommutantEquiv : G' ≃* LinearMap.GeneralLinearGroup E (F^n)`, the
  isomorphism of `G'` with the group of `E`-linear automorphisms of `F^n` (for any field
  extension `E/F`);
- `det_eq_norm_det_subfieldLinearMap` and `det_subtype_eq_map_norm`: the `F`-determinant of
  `g ∈ G'` is the norm of the `E`-determinant of `subfieldLinearMap g`;
- `character_det_comp_subtype`: for a homomorphism `κ : F^× → M`, the character `κ ∘ det_F`
  restricted to `G'` is `(κ ∘ N_{E/F}) ∘ det_E ∘ subfieldCommutantEquiv`.

## Proof

Part 1. `G'` is a centralizer, hence closed in the Hausdorff group `GL_n(F)`
(`Set.isClosed_centralizer`). If `c` centralizes `γ`, the Library's
`regularMatrixCentralizerAlgebra` applies because the characteristic polynomial of `γ` is
separable. It writes both `c` and each `δ ∈ E^×` (which commutes with `γ` because `γ ∈ G'`) as
polynomials in `γ`, so they commute.

Part 2. For `g ∈ G'` the matrix action `v ↦ g v` commutes with multiplication by every
`x ∈ E^×` (and trivially with `0`), so it is `E`-linear; this is `subfieldLinearMap g`. It is
multiplicative, so `g ↦ subfieldLinearMap g` is a homomorphism into the `E`-linear
automorphisms, whose inverse reads an `E`-linear automorphism as a matrix
(`ofLinearEquiv_mem_subfieldCommutant`). The restriction of scalars of `subfieldLinearMap g` to
`F` is `Matrix.toLin' g`, so Mathlib's `LinearMap.det_restrictScalars`
(`det_F(f) = N_{E/F}(det_E f)` for `E`-linear `f`) and `LinearMap.det_toLin'` give
`det g = N_{E/F}(det_E(subfieldLinearMap g))`. The dimension formula is Mathlib's
`Module.finrank_mul_finrank` with `dim_F F^n = n`. Finally `F^n` is finite dimensional over `E`,
and the basis `Module.finBasis E (F^n)` gives Mathlib's isomorphism
`Matrix.GeneralLinearGroup.toLin'` between `GL_{n'}(E)` and the `E`-linear automorphisms. The
automorphism attached to a matrix `M` is the conjugate of `Matrix.toLin' M` by the coordinate
isomorphism of the basis, so its determinant is `det M` (`LinearMap.det_conj`). Composing gives
`θ`.

## Relation to the source

In Waldspurger's VI 1 (printed p. 883) a finite extension `F'/F` of degree dividing `n` gives
`G' = GL(n', F')` with `n' = n / [F' : F]`, embedded in `G = GL(n, F)` by an `F`-linear
isomorphism `ψ : F'^{n'} → F^n`. With the module's `E` in the role of `F'` and the `E`-action
on `F^n` in the role of `ψ`, the image of `G'` is the group of `E`-linear elements of
`GL_n(F)`, and part 2 identifies it with `GL_{n'}(E)` as a group. The determinant identity is
the identity `ε ∘ det_G ∘ i_ψ = ε' ∘ det_{G'}` with `ε' = ε ∘ N_{F'/F}` used in the proof of
lemma VI 4 (printed p. 886). Part 1 gives the inclusion of the centralizer of a regular
semisimple element of `G'` in `G'`, which that proof uses as `T_ψ = i_ψ(T')`. The module does
not show that `θ` is a homeomorphism.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), VI 1 (the groups `G'` and the embeddings `ψ`, printed
p. 883) and VI 4 (the proof of the lemma, printed pp. 885–886).

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
