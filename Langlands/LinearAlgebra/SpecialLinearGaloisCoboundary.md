# Hilbert 90 for `SL_n`

Module: `Langlands.LinearAlgebra.SpecialLinearGaloisCoboundary`, namespace
`Langlands.LinearAlgebra.SpecialLinearGalois`.

For a Galois extension `K/F` and a finite nonempty index type `n`, every locally constant
`1`-cocycle `c : Gal(K/F) → SL_n(K)`, for the Galois action on matrix entries, is a coboundary:
`c(σ) = a σ(a)⁻¹` for some `a ∈ SL_n(K)`. This is `H¹(K/F, SL_n) = 1`, which follows from
`H¹(K/F, GL_n) = 1` (J.-P. Serre, *Galois Cohomology*, Springer 1997 (source id
`serre-1997-galois-cohomology`), Chap. III, §1.1, Lemma 1, printed p. 122) through the
determinant.

## Declarations

- `exists_fixed_det_one` (finite form): for a finite Galois extension `L/K` and a cocycle
  `g : Gal(L/K) → GL_n(L)` with determinant-one values there is `P` with `det P = 1` and
  `g_σ σ(P) = P` for every `σ`.
- `exists_openNormalSubgroup_cocycle`: a locally constant cocycle is trivial on some open normal
  subgroup `H`, is right `H`-invariant, and has entries fixed by `H`.
- `exists_coboundary`: the statement above.

## Proofs

`exists_fixed_det_one`. The Library's `GL_n` Hilbert 90,
`Langlands.LinearAlgebra.GaloisFixedBasis.exists_fixed`, gives `P ∈ GL_n(L)` with
`g_σ σ(P) = P`. Taking determinants, `σ(det P) = det P` for every `σ`, so `det P = a` lies in `K`
(`IsGalois.mem_range_algebraMap_iff_fixed`) and is non-zero. Multiplying `P` on the right by the
diagonal matrix `diag(a⁻¹, 1, …, 1)` over `K`, which every `σ` fixes, gives a solution of
determinant `1`.

`exists_openNormalSubgroup_cocycle`. The cocycle identity gives `c(1) = 1`; the fibre of `c`
over `1` is a clopen neighbourhood of `1`, so it contains an open normal subgroup `H`
(`IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one`). Then
`c(σν) = c(σ) σ(c(ν)) = c(σ)` for `ν ∈ H`, and `ν(c(σ)) = c(νσ) = c(σ · σ⁻¹νσ) = c(σ)` by
normality.

`exists_coboundary`. Let `L` be the fixed field of `H`; it is finite and Galois over `F`
(`InfiniteGalois.isOpen_iff_finite`, `InfiniteGalois.normal_iff_isGalois`), and the entries of
every `c(σ)` lie in `L`. Since `c` is constant on cosets of `H = Gal(K/L)`, it descends along the
surjective restriction `Gal(K/F) → Gal(L/F)` (`AlgEquiv.restrictNormalHom`) to a
determinant-one `GL_n(L)`-valued cocycle of `Gal(L/F)`. The finite form gives `P ∈ SL_n(L)`, and
its image `a ∈ SL_n(K)` satisfies `c(σ) σ(a) = a`, i.e. `c(σ) = a σ(a)⁻¹`.
