# Relative cochains for `SU(p, n - p)` with unitary coefficients: the Laplacian argument

This module proves that the two statements `SpecialLinearUnitaryTrickStatement` (Weyl's
unitary trick for `𝔰𝔩_n(ℂ)`) and `SpecialUnitaryRegularHarmonicStatement` (harmonic forms on
`𝔭` with regular coefficients are concentrated in degree `p (n - p)`) together imply
`SpecialUnitaryRegularCochainVanishingStatement` and hence the regular case of the
Vogan–Zuckerman vanishing theorem, `SpecialUnitaryRegularVanishingStatement`:

- `specialUnitaryRegularCochainVanishing_of_unitaryTrick_of_harmonic`,
- `specialUnitaryRegularVanishing_of_unitaryTrick_of_harmonic`.

The module does not prove the two statements it assumes. The argument is a Laplacian
computation on relative cochains with coefficients in `V ⊗ F`, using the operators
of `Langlands.Representation.Archimedean.CochainWedgeContraction`. All declarations are in
namespace `Langlands.Archimedean`.

## Source

Vogan and Zuckerman, *Unitary representations with non-zero cohomology*, Compositio
Math. 53 (1984), Proposition 5.4(c) (printed p. 74), stated with a reference to Borel and
Wallach: for an irreducible unitary representation with Harish-Chandra module `H_K` and an
irreducible finite-dimensional `F` on which the Casimir operator acts by the same scalar,
`H^*(𝔤, 𝔨; H_K ⊗ F) ≅ Hom_𝔨(Λ^* 𝔭, H_K ⊗ F)`: the differentials of the relative complex
vanish. The underlying computation is that, for the inner product on `V ⊗ F` built from the
unitary structure of `V` and an `𝔰𝔲(n)`-invariant inner product on `F`, the Laplacian of the
relative complex is the difference of the two Casimir operators. This module carries out a
refined form of that computation for `𝔤 = 𝔰𝔩_n(ℂ)`, `𝔨 = 𝔰(𝔤𝔩_p × 𝔤𝔩_{n-p})`. It splits the
action `π ⊗ 1 + 1 ⊗ σ` of `𝔭 = 𝔭⁺ ⊕ 𝔭⁻` on the coefficients `V ⊗ F` into four pieces with
wedge operators `ε_r`. On arguments in `𝔭` the bracket terms of the relative differential
vanish (`[𝔭⁺, 𝔭⁻] ⊆ 𝔨` and `[𝔭⁺, 𝔭⁺] = [𝔭⁻, 𝔭⁻] = 0`), and there the sum of the `ε_r` is the
differential; the compact block enters through the `𝔨`-equivariance of relative cochains.
The module shows that, when the Casimir operators agree, each `ε_r` and each of the matching
contractions `ι_r` (whose multiples `(q + 1) ι_r` are the adjoints of the `ε_r`) kills every
relative cochain. That finer vanishing is what
`SpecialUnitaryRegularHarmonicStatement` needs as input.

## Conventions

- `𝔤 = 𝔰𝔩_n(ℂ)`, `e = diag(1_p, 0_{n-p})` (`firstBlockIdempotent`) and
  `e' = diag(0_p, 1_{n-p})` (`secondBlockIdempotent`). For `x ∈ 𝔤`, `x⁺ = e x e'` is the upper
  right block (`specialUnitaryUpperBlock`), `x⁻ = e' x e` the lower left block
  (`specialUnitaryLowerBlock`) and `x_𝔨 = e x e + e' x e' = x - x⁺ - x⁻`
  (`specialUnitaryCompactBlock`), which lies in `𝔨 = specialUnitaryCompactLie n p`
  (`specialUnitaryCompactBlock_mem`). So `𝔤 = 𝔨 ⊕ 𝔭⁺ ⊕ 𝔭⁻`.
- For `β = (i, j) ∈ Fin n × Fin n`, `E_β = slCasimirLeft ℂ (Fin n) β` and
  `E'_β = slCasimirRight ℂ (Fin n) β` are the trace-zero projections of the matrix units
  `E_{ij}` and `E_{ji}`; `∑_β E_β ⊗ E'_β` is the Casimir tensor of the trace form, and
  `Ω_C = slCasimir C = ∑_β C(E_β) C(E'_β)` for a representation `C`. For `i ≠ j`,
  `E_{(i,j)}` is the matrix unit itself (`val_slCasimirLeft_of_ne`).
- For representations `π` of `𝔤` on `V` and `σ` on `F`, `A = π ⊗ 1` (`rTensorLieHom F π`) and
  `B = 1 ⊗ σ` (`lTensorLieHom V σ`) are commuting representations on `V ⊗ F` whose sum is the
  tensor product representation `lieTensorRepresentation π σ`
  (`lieTensorRepresentation_apply_eq_add`, `rTensorLieHom_mul_lTensorLieHom`).

## Definitions

- `firstBlockIdempotent n p`, `secondBlockIdempotent n p`: the idempotents `e`, `e'`.
- `specialUnitaryCompactBlock n p`: the linear projection `x ↦ x - x⁺ - x⁻` onto `𝔨`.
- `offBlockBracket n p x β = [x⁺, (E'_β)⁻] + [x⁻, (E'_β)⁺]`.
- `laplacianWedgeFamily n p A B : Fin 4 → (𝔤 →ₗ End M)`, for representations `A`, `B` of `𝔤`
  on a complex vector space `M`: the four maps `T_0(x) = A(x⁺)`, `T_1(x) = A(x⁻)`,
  `T_2(x) = B(x⁺)`, `T_3(x) = B(x⁻)`.
- `laplacianContractionFamily n p A B : Fin 4 → Fin n × Fin n → End M`: the four families
  `S_{0,β} = -A((E'_β)⁻)`, `S_{1,β} = -A((E'_β)⁺)`, `S_{2,β} = B((E'_β)⁻)`,
  `S_{3,β} = B((E'_β)⁺)`. Below, `ε_r = wedgeOperator T_r` and
  `ι_r = contractionOperator S_r E` with `E = slCasimirLeft ℂ (Fin n)`; for the inner product
  on `V ⊗ F` used below, every `S_{r,β}` is the adjoint of `T_r(E_β)`, so that
  `⟨ε_r φ, ψ⟩ = (q + 1) ⟨φ, ι_r ψ⟩` for the pairing `cochainPairing` and `φ` of degree `q`.
- `rTensorLieHom F π`, `lTensorLieHom V σ`: the actions `x ↦ π(x) ⊗ 1` and `x ↦ 1 ⊗ σ(x)`
  on `V ⊗ F`, as Lie algebra homomorphisms.
- `functionalTensor ℓ = ℓ ⊗ 1 : V ⊗ F → F` for a linear functional `ℓ` on `V`.
- `tensorInnerForm b h`: for positive definite Hermitian forms `b` on `V` and `h` on `F`
  (as `InnerProductSpace.Core`), the sesquilinear form on `V ⊗ F` with
  `⟨v ⊗ w, v' ⊗ w'⟩ = b(v, v') h(w, w')`: Mathlib's inner product on the tensor product of the
  inner product spaces defined by `b` and `h`.

## Results

Matrix identities (over any commutative ring, for complementary idempotents `e`, `e'`):
`sum_offBlock_lie_tmul` (the `𝔨 ⊗ 𝔭` component of the invariance of the Casimir tensor of
`𝔤𝔩_n`) and `sum_block_decomposition_tmul` (the decomposition of the Casimir tensor along
`𝔭⁻ ⊗ 𝔭⁺ ⊕ 𝔭⁺ ⊗ 𝔭⁻ ⊕ 𝔨 ⊗ 𝔨`), with their `𝔰𝔩_n` forms

- `sum_offBlockBracket_tmul`:
  `∑_β Z(x, β) ⊗ E_β = ∑_β (E_β)_𝔨 ⊗ [(E'_β)_𝔨, x⁺ + x⁻]`, `Z = offBlockBracket`;
- `sum_block_slCasimir_tmul`:
  `∑_β ((E'_β)⁻ ⊗ (E_β)⁺ + (E'_β)⁺ ⊗ (E_β)⁻ + (E_β)_𝔨 ⊗ (E'_β)_𝔨) = ∑_β E_β ⊗ E'_β`.

`specialUnitaryUpperBlock_slCasimirLeft` and `specialUnitaryLowerBlock_slCasimirLeft` give the
blocks of `E_{(a,b)}`: `E_{(a,b)}` itself if `a < p ≤ b` (respectively `b < p ≤ a`), else `0`.
`eq_sum_smul_slCasimirLeft`: `x = ∑_{a,b} x_{ab} E_{(a,b)}`, so the `E_β` span `𝔤`.

The Laplacian identity, for representations `A`, `B`, `ρ` of `𝔤` on `M`:

- `sum_laplacianFamily_commutator`: `∑_r [T_r(x), S_{r,β}] = B(Z(x, β)) - A(Z(x, β))`.
- `sum_laplacianFamily_casimir`: if `A` and `B` commute,
  `∑_r ∑_β S_{r,β} T_r(E_β) + ∑_β (B - A)((E_β)_𝔨) (A + B)((E'_β)_𝔨) = Ω_B - Ω_A`.
- `sum_laplacianFamily_commutator_cochain`: for a relative cochain `f` of `ρ`
  (`f ∈ relativeCochains ρ 𝔨 i`),
  `∑_r ∑_k ∑_β [T_r(y_k), S_{r,β}] f(y with y_k replaced by E_β)
    = ∑_β (B - A)((E_β)_𝔨) ρ((E'_β)_𝔨) f(y)`.
- `sum_laplacian_apply`: if `ρ = A + B` with `A`, `B` commuting, then for every relative
  cochain `f` of degree `q + 1`,
  `∑_r ((ι_r ε_r f)(y) + (ε_r ι_r f)(y)) = Ω_B f(y) - Ω_A f(y)`;
  `sum_laplacian_apply_zero` is the degree-`0` case `∑_r (ι_r ε_r f)(y) = Ω_B f(y) - Ω_A f(y)`.

Unitarity and adjointness:

- `inner_matrixUnit_offBlock`: if `b(π(X) v, w) + b(v, π(X) w) = 0` for every `X ∈ 𝔤` with
  `Xᴴ J + J X = 0` (`J = signatureMatrix n p`, so `X` runs over `𝔰𝔲(p, n - p)`), then
  `b(π(E_{(a,c)}) v, w) = -b(v, π(E_{(c,a)}) w)` whenever `a`, `c` lie in different blocks.
- `inner_matrixUnit_skew`: if `h(σ(X) u, w) + h(u, σ(X) w) = 0` for every skew-Hermitian
  `X ∈ 𝔤`, then `h(σ(E_{(a,c)}) u, w) = h(u, σ(E_{(c,a)}) w)` for `a ≠ c`.
- `tensorInnerForm_rTensor`, `tensorInnerForm_lTensor`: adjoints pass to `g ⊗ 1` and `1 ⊗ g`.
- `tensorInnerForm_laplacianFamily`: under both hypotheses, for `A = π ⊗ 1` and `B = 1 ⊗ σ`,
  `⟨T_r(E_β) z, z'⟩ = ⟨z, S_{r,β} z'⟩` for all `r`, `β`, `z`, `z'` in `V ⊗ F`.
- `tensorInnerForm_conj`, `tensorInnerForm_re_nonneg`, `tensorInnerForm_definite`: the form
  is Hermitian and positive definite.

Vanishing:

- `eq_zero_of_forall_functionalTensor_eq_zero`: a tensor killed by every `ℓ ⊗ 1` is zero.
- `eq_zero_of_specialUnitaryRegularHarmonic`: let `p ≤ n` and let `σ` be a
  finite-dimensional irreducible representation of `𝔰𝔩_n(ℂ)` on `F` with regular highest
  weight (`HasRegularHighestWeight`). Given `SpecialUnitaryRegularHarmonicStatement`, a
  `V ⊗ F`-valued `i`-form `f` with `i ≠ p (n - p)` that vanishes when an argument lies in
  `𝔨`, is killed by `1 ⊗ ∂` and `1 ⊗ ∂̄`, and satisfies the two contraction conditions of that
  statement with `1 ⊗ σ` in place of `σ`, is zero.
- `relativeCochains_lieTensorRepresentation_eq_bot`: let `p ≤ n`, `b` a positive definite
  Hermitian form on `V` for which `𝔰𝔲(p, n - p)` acts by skew-Hermitian operators through `π`,
  `σ` a finite-dimensional irreducible representation of `𝔰𝔩_n(ℂ)` on `F` of regular highest
  weight with a positive definite Hermitian form `h` for
  which `𝔰𝔲(n)` acts by skew-Hermitian operators, and suppose `Ω_{1⊗σ} = Ω_{π⊗1}` on `V ⊗ F`.
  Then, given `SpecialUnitaryRegularHarmonicStatement`, the relative cochains
  `relativeCochains (lieTensorRepresentation π σ) 𝔨 i` are `0` for every `i ≠ p (n - p)`.
  No irreducibility, admissibility or `(𝔤, K)`-module structure of `V` is used.
- `specialUnitaryRegularCochainVanishing_of_unitaryTrick_of_harmonic`:
  `SpecialLinearUnitaryTrickStatement → SpecialUnitaryRegularHarmonicStatement →
  SpecialUnitaryRegularCochainVanishingStatement`.
- `specialUnitaryRegularVanishing_of_unitaryTrick_of_harmonic`:
  `SpecialLinearUnitaryTrickStatement → SpecialUnitaryRegularHarmonicStatement →
  SpecialUnitaryRegularVanishingStatement`, by
  `specialUnitaryRegularVanishing_of_cochainVanishing`.

## Proofs

**Matrix identities.** Both Casimir identities are proved in `𝔤𝔩_n` from
`sum_mul_single_mul_tmul` (`∑ u E_{ij} v ⊗ E_{ji} = ∑ E_{ij} ⊗ v E_{ji} u`), applied after a
linear map on the second factor (`sum_mul_single_mul_tmul_map` and its variants), and the
relations `e² = e`, `e'² = e'`, `e e' = e' e = 0`, `e + e' = 1`; they are then pushed to
`𝔰𝔩_n` by the trace-zero projection `slProjection`, which commutes with brackets and with the
block maps (`slProjection_upper`, `slProjection_lower`, `slProjection_diagonalBlocks`,
`slProjection_lie`). The block formulas for `E_{(a,b)}` are entrywise computations.

**Laplacian identity.** `sum_laplacianFamily_commutator` expands the four commutators with
`A(⁅x, y⁆) = [A(x), A(y)]` and `B` likewise. `sum_block_casimir_apply` applies
`u ⊗ w ↦ C(u) C(w) t` to `sum_block_slCasimir_tmul`, and `sum_laplacianFamily_casimir`
combines the `A`- and `B`-versions, using `A(x) B(y) = B(y) A(x)` and the symmetry
`β ↦ (j, i)` of the Casimir tensor to identify `∑_β B((E_β)_𝔨) A((E'_β)_𝔨)` with
`∑_β A((E_β)_𝔨) B((E'_β)_𝔨)`. For `sum_laplacianFamily_commutator_cochain`, apply the bilinear
map `(u, w) ↦ (B - A)(u) f(y with y_k replaced by w)` to `sum_offBlockBracket_tmul`; since
`f` vanishes when an argument lies in `𝔨` and `[(E'_β)_𝔨, (y_k)_𝔨] ∈ 𝔨`, the argument
`[(E'_β)_𝔨, y_k⁺ + y_k⁻]` may be replaced by `[(E'_β)_𝔨, y_k]`; summing over `k`, the
`𝔨`-equivariance of `f` turns `∑_k f(y with y_k replaced by [Y, y_k])` into `ρ(Y) f(y)` for
`Y = (E'_β)_𝔨 ∈ 𝔨`. Finally `sum_laplacian_apply` writes `ι_r ε_r` and `ε_r ι_r` with
`contractionOperator_wedgeOperator_apply` and `wedgeOperator_contractionOperator_apply`: the
diagonal terms give `∑_r ∑_β S_{r,β} T_r(E_β) f(y)` and the remaining terms are the commutator
sum, so with `ρ = A + B` the total is `Ω_B f(y) - Ω_A f(y)` by `sum_laplacianFamily_casimir`.

**Unitarity.** For `a`, `c` in different blocks and `z ∈ ℂ`, `X = z E_{ac} + z̄ E_{ca}`
satisfies `Xᴴ J + J X = 0` (`single_add_single_conjTranspose_mul_diagonal`, since
`J_{aa} = -J_{cc}`); expanding the skewness for `z = 1` and `z = i` with the sesquilinearity
of `b` gives two linear relations among the four numbers `b(π(E_{ac}) v, w)`,
`b(π(E_{ca}) v, w)`, `b(v, π(E_{ac}) w)`, `b(v, π(E_{ca}) w)`, whose combination
`(first + i · second) / 2` is the claim. For `σ` the same is done with the skew-Hermitian
`X = z E_{ac} - z̄ E_{ca}` (`single_sub_single_conjTranspose`). The sesquilinearity lemmas
for an `InnerProductSpace.Core` in the second argument are
`Langlands.FiniteTensor.InvariantPositiveFormProof.core_inner_add_right` and
`core_inner_smul_right`. `tensorInnerForm_laplacianFamily` checks the four cases `r = 0, 1, 2, 3`:
by the block formulas (`specialUnitaryUpperBlock_slCasimirLeft`,
`specialUnitaryLowerBlock_slCasimirLeft`), `T_r(E_{(a,c)})` and `S_{r,(a,c)}` are both given by
an explicit formula when `(a, c)` satisfies a cross-block condition and are both `0` otherwise,
with the same condition for both (for instance `T_0(E_{(a,c)}) = A(E_{(a,c)})` and
`S_{0,(a,c)} = -A(E_{(c,a)})` when `a < p ≤ c`, and `T_0(E_{(a,c)}) = 0 = S_{0,(a,c)}`
otherwise). In the cross-block case the adjointness follows from the two unitarity lemmas and
`tensorInnerForm_rTensor` / `tensorInnerForm_lTensor` (induction on tensors); otherwise both
sides are `0`. The properties of `tensorInnerForm` are those of Mathlib's tensor product inner
product (`TensorProduct.inner_tmul` holds by definition).

**Vanishing.** In `relativeCochains_lieTensorRepresentation_eq_bot`, a relative cochain `f`
of degree `q + 1` satisfies `∑_r (ι_r ε_r f + ε_r ι_r f) = (Ω_B - Ω_A) f = 0`, so by
`wedgeOperator_eq_zero_of_sum_laplacian` (with `tensorInnerForm_laplacianFamily` as the
adjointness hypothesis) every `ε_r f` and `ι_r f` vanishes on tuples of `E`'s, hence everywhere
(`alternatingMap_eq_zero_of_apply_comp_eq_zero` with `eq_sum_smul_slCasimirLeft`); in degree
`0` the same follows from `wedgeOperator_eq_zero_of_sum_laplacian_zero`. Then `ε_2 f = 0` and
`ε_3 f = 0` are the conditions `(1 ⊗ ∂) f = 0` and `(1 ⊗ ∂̄) f = 0`, and `ι_2 f = 0`,
`ι_3 f = 0` give the two contraction conditions in every slot
(`sum_apply_update_eq_zero_of_contractionOperator_eq_zero`). In
`eq_zero_of_specialUnitaryRegularHarmonic`, `(ℓ ⊗ 1) ∘ f` is an `F`-valued form satisfying all
hypotheses of `SpecialUnitaryRegularHarmonicStatement` (because `ℓ ⊗ 1` intertwines `1 ⊗ σ(x)`
with `σ(x)`, `functionalTensor_lTensor`, and the sums over `β = (a, c)` reduce to the sums over
`a < p ≤ c` by the block formulas), so it is `0` for every `ℓ`, and `f = 0` by
`eq_zero_of_forall_functionalTensor_eq_zero` (coordinates in a basis of `V`,
`TensorProduct.equivFinsuppOfBasisLeft`).

In `specialUnitaryRegularCochainVanishing_of_unitaryTrick_of_harmonic`, the form `b` is the one
given by `IsSpecialUnitaryUnitarizable`, `h` is supplied by `SpecialLinearUnitaryTrickStatement`,
and `slCasimir_lTensorLieHom` (`Ω_{1⊗σ} = 1 ⊗ Ω_σ`) and `slCasimir_rTensorLieHom`
(`Ω_{π⊗1} = Ω_π ⊗ 1`) turn `Ω_π = c · 1` and `Ω_σ = c · 1` into `Ω_{1⊗σ} = c · 1 = Ω_{π⊗1}` on
`V ⊗ F`.
