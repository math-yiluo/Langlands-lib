# Integral matrices of continuous `ℓ`-adic representations of compact groups

Let `ℓ` be a prime, `ℚ̄_ℓ = PadicAlgCl ℓ` (Mathlib's fixed algebraic closure
`AlgebraicClosure ℚ_[ℓ]` of `ℚ_ℓ`, with the spectral norm extending the `ℓ`-adic norm), `G` a
compact topological group and `ρ` a representation of `G` on a finite-dimensional
`ℚ̄_ℓ`-vector space `V` whose matrix coefficients `g ↦ φ (ρ g v)` (`φ ∈ V^*`, `v ∈ V`) are
continuous. For an intermediate field `L` of `ℚ̄_ℓ / ℚ_ℓ`, `𝒪_L` is
weil-conjectures' ring of integers `PadicAlgCl.integers ℓ L` (the elements of norm `≤ 1`) and
`IntegralMatrices.integersMap ℓ L : 𝒪_L → ℚ̄_ℓ` its inclusion (`integersMap_injective`).

## Main results

**`IntegralMatrices.exists_integral_matrices`.** There are a finite extension `L` of `ℚ_ℓ`
inside `ℚ̄_ℓ`, a basis `b` of `V` indexed by `Fin n`, `n = dim V`, and a monoid homomorphism
`A : G →* M_n(𝒪_L)` with `LinearMap.toMatrix b b (ρ g) = (A g).map (integersMap ℓ L)` for every
`g`.

**`residueMatrixHom`.** For a local ring `R` and a monoid homomorphism `A : G →* M_ι(R)` from a
group, the entrywise reduction modulo the maximal ideal, as a homomorphism
`G →* GL_ι(R/𝔪_R)` (`MonoidHom.toHomUnits`: in a group every image is invertible).
`coe_residueMatrixHom_apply` gives its matrices.

**`IntegralMatrices.exists_integral_matrices_isOpen_ker`.** The data of
`exists_integral_matrices` can be chosen so that, in addition, the kernel of
`residueMatrixHom A : G → GL_n(𝒪_L/𝔪_L)` is open in `G`.

**`IntegralMatrices.ringChar_residueField`.** The residue field of `𝒪_L` has characteristic
`ℓ`, since `ℓ` lies in the maximal ideal (weil-conjectures'
`PadicAlgCl.natCast_mem_maximalIdeal_integers`).

## Proofs

`exists_integral_matrices`. Take any basis `b₀` of `V`. The matrix coefficients of `ρ` in `b₀`
are continuous, so they all lie in one finite extension `L` of `ℚ_ℓ`
(weil-conjectures' `PadicAlgCl.exists_finiteDimensional_forall_mem`), and by compactness of `G`
each is bounded; the sum of the bounds is a common bound. weil-conjectures'
`PadicAlgCl.exists_lattice_of_forall_mem` then gives an `𝒪_L`-submodule `T` of `V`, free of rank
`n`, spanning `V` over `ℚ̄_ℓ` and stable under every `ρ g` (the `𝒪_L`-span of the orbit of
`b₀`). If `n = 0` take `b = b₀` and `A = 1`. Otherwise let `β` be a basis of `T` over `𝒪_L`; its
vectors span `V` and are `n` in number, so they form a basis `b` of `V`
(`basisOfTopLeSpanOfCardEqFinrank`). Let `A g` be the matrix of `ρ g` restricted to `T` in `β`;
then `ρ g (b j) = ∑ₖ (A g)ₖⱼ b k`, which is the matrix identity. Since `integersMap` is
injective, `A 1 = 1` and `A (g h) = A g · A h` follow from the same identities for
`LinearMap.toMatrix`.

`mem_maximalIdeal_of_norm_lt_one`: an element `a` of `𝒪_L` of norm `< 1` is not a unit, since a
right inverse `v` has norm `≤ 1` and `‖a‖ ‖v‖ = 1`.

`exists_integral_matrices_isOpen_ker`. The entries `g ↦ A g i j` are continuous, being matrix
coefficients `(b.coord i) (ρ g (b j))`. The set of `g` with `‖A g i j - δᵢⱼ‖ < 1` for all `i, j`
is an open neighbourhood of `1`, and it lies in the kernel of the reduction since each
`A g i j - δᵢⱼ` lies in the maximal ideal. A subgroup that is a neighbourhood of `1` is open
(`Subgroup.isOpen_of_mem_nhds`).
