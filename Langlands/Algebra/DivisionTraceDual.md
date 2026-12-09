# The reduced trace on the valuation ring of a local division algebra

Let `K` be a nonarchimedean local field and `D` a finite-dimensional central division algebra
over `K` of reduced degree `d = CentralSimple.reducedDegree K D`. Write `ordD` for the order of
`D` (the order of the reduced norm), `𝔭_D^n = lattice K D n`, so that `𝒪_D = lattice K D 0` and
`𝔭_D = lattice K D 1`, `ϖ = uniformizer K D` for an element of order one, `k_K` and `k_D` for
the residue fields, and `Trd = CentralSimple.reducedTraceLinear K D` for the reduced trace.

The module proves three facts about `Trd` on `𝒪_D`:

- `Trd(𝒪_D) ⊆ 𝒪_K` and `Trd(𝔭_D) ⊆ 𝔭_K`;
- some `u ∈ 𝒪_D` has `Trd u` a unit of `𝒪_K`;
- the dual of `𝒪_D` under the pairing `(x, y) ↦ Trd(x y)` is `𝔭_D^{1-d}`: for `y ∈ D`,
  `Trd(x y) ∈ 𝒪_K` for every `x ∈ 𝒪_D` iff `y ∈ 𝔭_D^{1-d}`.

The last statement is the classical computation of the inverse different of the maximal order
of a local division algebra (the different is `𝔭_D^{d-1}`). It is used in this form in
J. D. Rogawski, *Representations of GL(n) and division algebras over a p-adic field*, Duke
Math. J. 50 (1983), proof of Lemma 3.1, printed p. 176: at conductor zero, the Fourier transform
of the characteristic function of `M_l(𝒪_D)` is a multiple of the characteristic function of
`𝔭_D^{1-d} M_l(𝒪_D)`. Since `ordD` takes the value `d · ord_K a` on a scalar `a`, `𝔭_D^{1-d} = ϖ_K^{-1} 𝔭_D` for
a uniformizer `ϖ_K` of `K`.

## Statements

All declarations are in the namespace `Langlands.CentralDivision`.

Orders of scalars and sums:

- `ordD_algebraMap`: `ordD (algebraMap a) = d · ordK a`, with `ordK` from
  `Langlands.Algebra.DivisionColumnDegree`.
- `algebraMap_mem_lattice_zero_iff`, `algebraMap_mem_lattice_one_iff`: a scalar `a` lies in
  `𝒪_D` (in `𝔭_D`) iff `v(a) ≤ 1` (iff `v(a) < 1`), where `v = valuation K`.
- `sum_mem_lattice_iff`: if the nonzero terms of a finite sum have pairwise distinct orders,
  the sum lies in `𝔭_D^n` iff every term does.

The subfield `K(ϖ)`:

- `uniformizerField K D`: the subalgebra `K[ϖ]` (`residueGeneratorSubalgebra K D ϖ`), with its
  field structure.
- `ordD_smul_uniformizer_pow`: `ordD (a ϖ^k) = d · ordK a + k` for `a ≠ 0`;
  `uniformizer_terms_injective`: for `k < d` these orders are pairwise distinct
  (`eq_of_mul_add_eq` is the arithmetic step).
- `linearIndependent_uniformizer_pow`, `finrank_uniformizerField` (`[K(ϖ) : K] = d`),
  `uniformizerBasis K D` (the basis `1, ϖ, …, ϖ^{d-1}`), `coe_eq_sum_uniformizerBasis`.
- `exists_algebraMap_sub_mem_lattice_one`: for `w ∈ K(ϖ) ∩ 𝒪_D` there is `a ∈ 𝒪_K` with
  `w - a ∈ 𝔭_D`.

Residual independence and the chart (the residue field and its `k_K`-algebra structure are the
library's `localDivisionResidueField K D` and `localDivisionResidueAlgebra K D`; `integers K D`,
`residue K D` and `residueMap K D` are from `Langlands.Algebra.DivisionMatrixReduction`):

- `coe_mem_lattice_zero`, `residueMap_eq_zero_iff_mem_lattice_one`, `algebraMap_residue`.
- `sum_mul_mem_lattice_iff`: if `y_i ∈ 𝒪_D` have `k_K`-linearly independent residues and
  `c_i ∈ K(ϖ)`, then `∑ y_i c_i ∈ 𝔭_D^n` iff every `c_i ∈ 𝔭_D^n`.
- `residueBasis K D` (a `k_K`-basis of `k_D` indexed by `Fin d`), `residueLift K D i ∈ 𝒪_D`
  (lifts, `residueMap_residueLift`), `linearIndependent_residueLift`.
- `liftCombination K D : (Fin d → K(ϖ)) →ₗ[K] D`, `c ↦ ∑ y_i c_i`, and the isomorphism
  `liftCombinationEquiv K D`; `coord K D x` are the coordinates of `x`, with `sum_mul_coord`,
  `coord_add`, `coord_smul`, `coord_sum`, `coord_eq_iff`, `coord_mul`
  (`coord (x e) = coord x · e` for `e ∈ K(ϖ)`), `coord_residueLift`, `coord_mul_coord`.
- `leftMulCoord K D : D →ₐ[K] M_d(K(ϖ))`, `z ↦ (coord (z y_j) i)_{i j}`
  (`leftMulCoord_apply`).
- `traceChartHom K D : K(ϖ) ⊗_K D →ₐ[K(ϖ)] M_d(K(ϖ))`, `e ⊗ z ↦ e · leftMulCoord z`,
  `traceChartHom_bijective`, and the isomorphism `traceChart K D` (`traceChart_one_tmul`).
- `algebraMap_reducedTrace_eq_sum`: `Trd z = ∑_j coord (z y_j) j` in `D`.

The reduced trace on `𝒪_D`:

- `coord_mul_residueLift_mem_lattice`: `z ∈ 𝔭_D^n` implies `coord (z y_j) i ∈ 𝔭_D^n`.
- `valuation_reducedTrace_le_one`: `z ∈ 𝒪_D ⇒ v(Trd z) ≤ 1`.
- `valuation_reducedTrace_lt_one`: `z ∈ 𝔭_D ⇒ v(Trd z) < 1`.
- `exists_valuation_reducedTrace_eq_one`: some `u ∈ 𝒪_D` has `v(Trd u) = 1`.
- `ordD_eq_ordK_reducedNorm`: `ordD x = ordK (Nrd x)`; `baseUniformizer K D = Nrd ϖ ∈ K`, with
  `ordK_baseUniformizer` (`= 1`), `baseUniformizer_ne_zero` and
  `ordD_algebraMap_baseUniformizer_inv` (`= -d`).
- `forall_valuation_reducedTrace_mul_le_one_iff`: for `y ∈ D`,
  `(∀ x ∈ 𝒪_D, v(Trd(x y)) ≤ 1) ↔ y ∈ 𝔭_D^{1-d}`.

## Proofs

*No cancellation.* Take a nonzero term of least order; the other terms lie in the next lattice,
so the sum has exactly that order (`ordD_add_of_mem`).

*`K(ϖ)`.* The terms `a_k ϖ^k` with `k < d` have orders `d · ordK a_k + k`, pairwise distinct, so
by no cancellation the powers `1, …, ϖ^{d-1}` are linearly independent; with the library bound
`[K(ϖ) : K] ≤ d` they form a basis. If `w = ∑ a_k ϖ^k` is integral, every term is integral, so
every `a_k` is integral and the terms with `k ≥ 1` lie in `𝔭_D`; hence `w ≡ a_0`.

*Residual independence.* Suppose some `c_i ∉ 𝔭_D^n` and let `m < n` be the least order of a
nonzero `c_i`. Put `w_i = c_i ϖ^{-m} ∈ K(ϖ) ∩ 𝒪_D` and choose `a_i ∈ 𝒪_K` with `w_i ≡ a_i`. Since
`∑ y_i c_i ∈ 𝔭_D^{m+1}`, the sum `∑ y_i w_i` and so `∑ y_i a_i` lie in `𝔭_D`. Reducing,
`∑ ā_i ȳ_i = 0` in `k_D`, so every `ā_i = 0`. But the coefficient of least order has
`w_{i_0} ∉ 𝔭_D`, a contradiction.

*The chart.* Residual independence with arbitrary `n` makes `liftCombination` injective. Both
sides have `K`-dimension `d²`, so it is an isomorphism. The coordinate map is compatible with
right multiplication by `K(ϖ)`. Hence `z ↦ (coord (z y_j) i)` is multiplicative, and it is a
`K`-algebra map. Together with the scalars of `K(ϖ)`, which commute with it, it gives
`traceChartHom`. This map is injective because `K(ϖ) ⊗_K D` is simple
(`CentralSimple.isSimpleRing_baseChange`). It is bijective since both sides have dimension `d²`
over `K(ϖ)`. The library's normalization `CentralSimple.algebraMap_reducedTraceLinear` then
computes `Trd z` as the trace of `leftMulCoord z`.

*Integrality.* For `z ∈ 𝔭_D^n` with `n = 0` or `1`, each `z y_j` lies in `𝔭_D^n`, so by residual
independence every coordinate does. Then `Trd z = ∑_j coord (z y_j) j` lies in `𝔭_D^n ∩ K`.

*A unit trace.* The field `k_K` is finite, so `k_D / k_K` is separable and its trace is a
nonzero linear form (`Algebra.trace_ne_zero`). Lift some `ū` with `Tr(ū) ≠ 0` to `u ∈ 𝒪_D`.
Write `u y_j = ∑_i y_i c_ij` and choose `a_ij ∈ 𝒪_K` with `c_ij ≡ a_ij`. Reducing gives
`ū ȳ_j = ∑_i ā_ij ȳ_i`, so `(ā_ij)` is the matrix of multiplication by `ū` in the residue basis,
and `Tr(ū) = ∑_j ā_jj`. Hence `A = ∑_j a_jj` is a unit. Also `Trd u = ∑_j c_jj ≡ A` modulo
`𝔭_K`, so `v(Trd u) = v(A) = 1`.

*The dual lattice.* For `y ∈ 𝔭_D^{1-d}` and `x ∈ 𝒪_D`, suppose `t = Trd(x y)` has `v(t) > 1`.
Then `ordK t ≤ -1`, so `x y t^{-1} ∈ 𝔭_D^{1-d+d} = 𝔭_D`. Its reduced trace is `1`, which
contradicts `Trd(𝔭_D) ⊆ 𝔭_K`. Conversely, let `y ∉ 𝔭_D^{1-d}`, so `ordD y ≤ -d`. Take `u` with a
unit trace and `π = Nrd ϖ`, which has `ordK π = 1` because `ordD` is the order of the reduced
norm. Then `x = π^{-1} u y^{-1} ∈ 𝒪_D` and `Trd(x y) = π^{-1} Trd u` has valuation
`v(π)^{-1} > 1`.
