# The Casimir element of a linear real reductive group

Module: `Langlands.Representation.RealReductive.CasimirElement`.

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group with Lie algebra
`𝔤 = R.lieAlgebra`, Cartan decomposition `𝔤 = 𝔨₀ ⊕ 𝔭` (`R.realKAlgebra`, `R.pSpace`, the `-1`
and `+1` eigenspaces of the positive involution `R.dagger`), and positive definite trace form
`R.lieTraceForm`. The module constructs the Casimir element of `U(𝔤_ℂ)` from an orthonormal basis
adapted to the Cartan decomposition and relates it to the sum of squares
`Δ = R.laplacian dπ Y = ∑ₐ dπ(1 ⊗ Yₐ)²` of the module `KFiniteLaplacian`.

## Main results

- `exists_adapted_orthonormal_basis`: there are `N`, a basis `Y : Fin N → 𝔤` orthonormal for
  `lieTraceForm`, and signs `s` with, for each `a`, either `sₐ = 1` and `Yₐ ∈ 𝔭`, or `sₐ = -1`
  and `Yₐ ∈ 𝔨₀`. The proof makes `𝔤` an inner product space with the trace form as inner product
  and joins orthonormal bases (`stdOrthonormalBasis`) of `𝔨₀` and of `𝔭`; the two spaces are
  orthogonal for the trace form (`lieTraceForm_eq_zero_of_mem`).
- `dagger_eq_smul_of_adapted`: for such signs, `Yₐ† = sₐ Yₐ` and `sₐ² = 1`.
- `casimir Y s = ∑ₐ sₐ (1 ⊗ Yₐ)²` in `U(𝔤_ℂ)`, and `casimir_mem_envelopingCenter`: if `Y` is a
  basis orthonormal for `lieTraceForm` with `Yₐ† = sₐ Yₐ` and `sₐ² = 1`, then `casimir Y s` lies
  in the centre `R.envelopingCenter`.
- `lift_casimir`: `dπ(casimir Y s) = ∑ₐ sₐ dπ(1 ⊗ Yₐ)²` for a Lie algebra representation `dπ`
  of `𝔤_ℂ`, and `laplacian_eq_lift_casimir_add`:
  `Δ = dπ(casimir Y s) + ∑ₐ (1 - sₐ) dπ(1 ⊗ Yₐ)²`. For an adapted basis the second sum is
  `2 ∑_{Yₐ ∈ 𝔨₀} dπ(1 ⊗ Yₐ)²`.

## Proof of centrality

- `Langlands.Archimedean.Kostant.mem_center_of_commute`: an element of `U(L)` commuting with every `ι x` is central,
  since the `ι x` generate `U(L)` as an algebra.
- The form `β(x, y) = Tr(L_{x y}) + Tr(L_{σ(y) σ(x)})` of an algebra involution `σ` of `𝔸`
  (`involutionInvariantForm`, with `regularTrace` the trace of left multiplication) is symmetric
  (`involutionInvariantForm_comm`) and invariant under commutators,
  `β([x, u], v) = -β(u, [x, v])` (`involutionInvariantForm_commutator`; it uses
  `regularTrace_mul_swap`, `Tr(L_{x y}) = Tr(L_{y x})`). On an eigenvector `σ y = s y` with
  `s² = 1` the trace form `involutionTraceForm σ y w` equals `s β(y, w)`
  (`involutionTraceForm_eq_mul_invariantForm`).
- `sign_mul_lieTraceForm_antisymm`: with `aⱼᵢ = ⟨Yⱼ, [X, Yᵢ]⟩` the coefficients of `ad X` in the
  orthonormal basis, `sᵢ aⱼᵢ + sⱼ aᵢⱼ = 0`.
- `sum_smul_symm_mul_eq_zero`: in an algebra, if `εᵢ aⱼᵢ + εⱼ aᵢⱼ = 0` for all `i, j`, then
  `∑ᵢ εᵢ ((∑ⱼ aⱼᵢ Dⱼ) Dᵢ + Dᵢ (∑ⱼ aⱼᵢ Dⱼ)) = 0`. Applied to `Dᵢ = 1 ⊗ Yᵢ`, this is
  `[1 ⊗ X, casimir Y s] = 0` for every `X ∈ 𝔤`; `ℂ`-linearity extends it to `𝔤_ℂ`.

## Relation to the literature

Since `β(Yₐ, Y_b)` is `sₐ` for `a = b` and `0` otherwise, the `β`-dual basis of `Y` is `sₐ Yₐ`, so
`casimir Y s` is the Casimir element `∑ₐ Yₐ Yᵃ` of the invariant form `β`. Wallach, *Real
Reductive Groups I* (1988), 3.4.9, printed p. 85, uses the elliptic operator `C - 2 C_K` formed
from the Casimir operators of `𝔤` and `𝔨`; `laplacian_eq_lift_casimir_add` is the corresponding
identity `Δ = dπ(C) + 2 ∑_{Yₐ ∈ 𝔨₀} dπ(1 ⊗ Yₐ)²` for the operator `Δ` used here.
