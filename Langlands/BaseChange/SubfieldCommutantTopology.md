# The topology of the group of `E`-linear elements of `GL_n(F)`

`Langlands.BaseChange.SubfieldCommutantTopology` proves
`subfieldCommutantTopology : SubfieldCommutantTopologyStatement`: an identification of the
group `G'` of `E`-linear elements of `GL_n(F)` with `GL_ι(E)` by matrices in an `E`-basis is a
homeomorphism.

## Setting

`K` is a field with a topology. `F` and `E` are fields that are topological rings and
`K`-algebras, and both carry the `K`-module topology (`IsModuleTopology K F`,
`IsModuleTopology K E`). `E` is an `F`-algebra with `K → F → E` a scalar tower, and `E` acts
`F`-linearly on `F^n`. For a `p`-adic field in the Library's sense (`PadicField`, with
`PadicField.TopologicalData`), `K` is `Padic p` and the module topology is part of the data.

`G' = subfieldCommutant F E n` (module `Langlands.BaseChange.SubfieldCommutantGroup`) is the
subgroup of `GL_n(F)` of `E`-linear elements, and `subfieldLinearMap g` is `g ∈ G'` as an
`E`-linear endomorphism of `F^n`. `GL_n(F)` and `GL_ι(E)` carry Mathlib's topology on the unit
group of a matrix ring (the topology induced by `u ↦ (u, u⁻¹)` with the product topology on
matrices), and `G'` the subspace topology.

## Statement

`SubfieldCommutantTopologyStatement` (universes of `K`, `F`, `E` and the index type `ι`): let
`ι` be a finite type, `B` an `E`-basis of `F^n` indexed by `ι`, and `θ : G' ≃* GL_ι(E)` a group
isomorphism with `Matrix.toLin B B (θ g) = subfieldLinearMap g` for every `g ∈ G'`, that is,
`θ g` is the matrix of `g` in the basis `B`. Then `θ` and `θ⁻¹` are continuous.

The module also packages `θ` as an isomorphism of topological groups,
`continuousMulEquivOfToLin : G' ≃ₜ* GL_ι(E)`.

## Proof

The local instance `isScalarTower_vec` makes `K` act on `F^n` through `E`; it follows from the
two scalar towers `K → F → E` and `F → E → F^n`. Two families of `K`-linear maps are defined:

- `coordLin K B i : F^n → E`, the `i`-th coordinate in the basis `B` (the `E`-linear coordinate
  map, with scalars restricted to `K`);
- `evalLin K B k : E^ι → F`, `x ↦ (∑ⱼ xⱼ B j)_k` (the `E`-linear map `B.equivFun.symm` followed
  by the `F`-linear `k`-th projection, with scalars restricted to `K`).

`F^n` and `E^ι` carry the `K`-module topology (Mathlib's `IsModuleTopology.instPi`), so both are
continuous by `IsModuleTopology.continuous_of_linearMap`.

`entry_eq_coordLin` reads the entries of `θ g` from the hypothesis on `θ` through
`LinearMap.toMatrix_toLin` and `LinearMap.toMatrix_apply`:
`(θ g)_{ij} = coordLin K B i (g · B j)`. `entry_symm_eq_evalLin` evaluates the hypothesis at
`θ⁻¹ N` on the standard basis vector `e_l` and uses `Matrix.toLin_apply`:
`(θ⁻¹ N)_{kl} = evalLin K B k (N · B.equivFun e_l)`. Matrix-vector multiplication is continuous
(`Continuous.matrix_mulVec`, using that `F` and `E` are topological rings), so every entry of
`θ g` is a continuous function of the matrix of `g`, and every entry of `θ⁻¹ N` a continuous
function of the matrix of `N`.

`continuous_of_toLin`: by Mathlib's `Units.continuous_iff`, a map into `GL_ι(E)` is continuous
when its values and the inverses of its values are continuous as matrices. For `θ` these are
the matrices of `θ g` and of `θ g⁻¹`, whose entries are continuous in the matrices of `g` and
`g⁻¹`, and these are continuous on `G'`. `continuous_symm_of_toLin` is the same argument for
`θ⁻¹`, after reducing continuity into the subspace `G'` to continuity into `GL_n(F)`
(`Topology.IsInducing.subtypeVal`) and using `(θ⁻¹ N)⁻¹ = θ⁻¹(N⁻¹)`.

## Relation to the source

In Waldspurger's paper the group `G' = GL(n', F')` is embedded in `G = GL(n, F)` by `i_ψ`
(VI 1), where `ψ` identifies `F'^{n'}` with `F^n` as `F`-vector spaces; the image of `i_ψ` is
the group of `F'`-linear elements of `GL(n, F)`. The proof of lemma VI 4 transports orbital
integrals and Haar measures between `G'` and its image, which uses without comment that `i_ψ` is
a homeomorphism onto its image. In this module the source's `F'` is the field `E`, `G'` is the
image `subfieldCommutant F E n`, and the inverse of `i_ψ` is `θ`, defined by an `E`-basis of
`F^n` (the inverse of `ψ`). The statement proves this topological fact for every isomorphism
given by matrices in an `E`-basis; it does not construct `θ` or choose the basis, and it does
not identify the Haar measures.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, Canad. J. Math. 43 (1991), VI 1 (the groups `G'` and the embeddings `i_ψ`, printed
p. 883) and VI 4 (the proof of the lemma, printed pp. 885–886).

- `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
