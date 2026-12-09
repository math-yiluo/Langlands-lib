# A `K`-invariant Laplacian on the Harish-Chandra module

Module: `Langlands.Representation.RealReductive.KFiniteLaplacian`.

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group with Lie algebra `𝔤`,
maximal compact subgroup `K`, and positive algebra involution `x ↦ x†` of `𝔸` (`R.dagger`);
the Cartan involution of `𝔤` is `X ↦ -X†` (`R.lieCartan`). For a basis `Y₁, …, Y_N` of `𝔤`
orthonormal for the trace form `⟨X, Y⟩ = involutionTraceForm R.dagger X Y`, positive definite
on `𝔤` because `†` is positive (`R.dagger_isPositive`), and a `(𝔤_ℂ, K)`-module `(ρ, dπ)`, this module
studies the operator

`Δ = ∑ₐ dπ(1 ⊗ Yₐ)²`.

It commutes with `K`. For the Harish-Chandra module of an admissible Fréchet representation,
every vector is annihilated by a nonzero polynomial in `Δ`. In
`Langlands.Representation.RealReductive.KFiniteAnalytic` this relation is the elliptic
equation that makes matrix coefficients of `K`-finite vectors real analytic.

Δ plays the part of the operator `Ω − 2Ω_K` in Knapp, *Representation Theory of Semisimple
Groups* (1986), proof of Theorem 8.7, printed pp. 210–211. There `Ω` and `Ω_K` are the Casimir
operators of `G` and `K`. With `Ω_K = −∑ Xᵢ²` for an orthonormal basis `Xᵢ` of `𝔨` and
`Yᵢ` of `𝔭`, the operator `Ω − 2Ω_K = ∑ Xᵢ² + ∑ Yᵢ²` is elliptic. Knapp works with a linear
connected reductive group and an admissible representation on a Hilbert space (`K` unitary,
finite `K`-type multiplicities) and a `K`-finite vector `u`, which he may take in a single
`K`-type `S_τ`. Admissibility makes `S_τ` finite-dimensional. `Ω` commutes with `π(K)` and
preserves `S_τ`, so a polynomial in `Ω` vanishes on `S_τ` (his (8.11)), and `Ω_K` acts on
`S_τ` by a scalar. Here `Δ` is the sum of squares itself, for an orthonormal basis of all of
`𝔤`. Its polynomial relation comes from Cayley–Hamilton for the operator induced by `Δ` on a
finite-dimensional space of `K`-intertwiners, whose finite dimension is again admissibility
(`exists_poly_annihilating_of_commute`). The arguments are written for this module.

## Orthonormal bases

- `sum_mul_self_orthogonal`: in an algebra over `ℂ`, a sum of squares `∑ₐ D'ₐ²` with
  `D'ₐ = ∑_b o_{ba} D_b` equals `∑_b D_b²` when the complex matrix `o` satisfies
  `o oᵀ = I`, that is `∑ₐ o_{ba} o_{ca} = δ_{bc}` (a bilinear condition, without complex
  conjugation). It is applied to the real orthogonal matrix of `Ad(k)`, viewed over `ℂ`.
- `lieTraceForm` (abbreviation) is the trace form `⟨X, Y⟩ = Tr(L_{X† Y}) + Tr(L_{Y† X})` of
  the involution `R.dagger`, restricted to `𝔤` (`involutionTraceForm`); `lieTraceForm_comm`
  records its symmetry.
- `exists_basis_orthonormal_smul`: for `X ≠ 0`, `𝔤` has a basis orthonormal for the trace
  form one of whose vectors is a multiple of `X`. The proof makes `𝔤` an inner product space
  with the trace form and applies `gramSchmidtOrthonormalBasis` to the constant family with
  value `X`. Gram–Schmidt turns this family into `X / ‖X‖` followed by zeros, and the
  orthonormal basis completing it has first vector `Y₀ = X / ‖X‖`, so `X = ‖X‖ Y₀`.
- `coe_sum_smul`, `repr_eq_lieTraceForm` (coordinates in an orthonormal basis are inner
  products) and `sum_lieTraceForm_mul` (Parseval's identity).
- `lieTraceForm_maximalCompactAdjoint`: the trace form is invariant under `Ad(k)` for
  `k ∈ K`, since `k† = k⁻¹`; `sum_lieTraceForm_maximalCompactAdjoint`: the real matrix `o` of
  `Ad(k)` in an orthonormal basis satisfies `o oᵀ = I`.

## The Laplacian

- `one_tmul_smul`: `1 ⊗ (r y) = r (1 ⊗ y)` in `𝔤_ℂ = ℂ ⊗ 𝔤`.
- `laplacian dπ Y = ∑ₐ dπ(1 ⊗ Yₐ) * dπ(1 ⊗ Yₐ)`.
- `dπ_maximalCompactAdjoint_eq_sum`: `dπ(1 ⊗ Ad(k) Yₐ)` expanded in the basis.
- `laplacian_commute`: if `ρ` and `dπ` satisfy the compatibility
  `ρ(k) dπ(X) v = dπ(Ad(k) X) ρ(k) v` (the only `(𝔤_ℂ, K)`-module axiom used) and `Y` is a
  basis orthonormal for the trace form, then `ρ(k) Δ = Δ ρ(k)`. Conjugating
  `Δ` by `ρ(k)` replaces each `Yₐ` by `Ad(k) Yₐ`, an orthogonal change of the summands, and
  `sum_mul_self_orthogonal` applies.

## Polynomial relations

- `exists_poly_annihilating_of_commute`: let `ρ` be a representation of a topological group
  `K` such that `k ↦ ℓ (ρ k v)` is continuous for every vector `v` and every linear functional
  `ℓ`, whose spaces of intertwiners `gkIntertwiners ρ d τ`
  from continuous representations `τ` on `ℂᵈ` are finite-dimensional, and let `Δ` commute
  with `ρ`. Then every `K`-finite vector `u` is annihilated by a nonzero polynomial in `Δ`.
  Proof: let `F` be the finite-dimensional span of the orbit of `u` and `τ` the matrix
  representation of `K` on `F` in a basis (continuous by the hypothesis on matrix
  coefficients). Composition with `Δ` maps the finite-dimensional space `𝓜` of intertwiners
  from `τ` into itself. Its characteristic polynomial (monic, hence nonzero) annihilates it by
  Cayley–Hamilton (`LinearMap.aeval_self_charpoly`). Applying this to the inclusion of `F`,
  an intertwiner, and evaluating at the coordinates of `u` gives the relation.
- `finiteDimensional_gkIntertwiners`: for admissible `π` and `ρ k x = π(k) x`, the
  intertwiners from a continuous matrix representation `τ` into the Harish-Chandra space are
  finite-dimensional: composing with the
  inclusion into `π.Space` embeds them in the finite-dimensional `intertwinersOf` space.
- `exists_poly_laplacian`: for admissible `π`, a Harish-Chandra module `(ρ, dπ)` of `π` and
  an orthonormal basis `Y`, every vector `u` of the Harish-Chandra space satisfies
  `∑_{j ≤ m} c_j Δ^j u = 0` with `c_m ≠ 0`.
