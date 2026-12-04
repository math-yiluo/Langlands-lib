# Gram-integral realizations of invariant subspaces

Module `Langlands.Analysis.GramFieldInvariantComponent` studies a bounded operator `T` that is
isometric on a subspace `D` and zero on `Dᗮ`. It shows that `T` detects every vector not
orthogonal to `D`, that the kernel of `T` is preserved by every map preserving `Dᗮ`, and that
multiplier relations on a family spanning `D` pass to all vectors. It then applies these facts to
the `L²` realization of `Langlands.Analysis.GramFieldL2Realization`.

Let `H` and `G` be complex inner product spaces and `D` a subspace of `H`. A bounded operator
`T : H →L[ℂ] G` is a *partial isometry with initial space `D`* (`IsPartialIsometry D T`) if

> `‖T x‖ = ‖x‖` for every `x ∈ D`, and `T x = 0` for every `x ∈ Dᗮ`.

The module proves:

> **Kernel** (`IsPartialIsometry.apply_eq_zero_iff`). If `D` has an orthogonal projection (for
> instance, `D` is closed in a complete space), then `T x = 0` if and only if `x ∈ Dᗮ`.
>
> **Nonvanishing** (`IsPartialIsometry.apply_ne_zero`). If `D` has an orthogonal projection,
> `v ∈ D` and `⟪v, y⟫ ≠ 0`, then `T y ≠ 0`.
>
> **Kernel invariance** (`IsPartialIsometry.apply_map_eq_zero`). If `D` has an orthogonal
> projection and a map `R : H → H` satisfies `R x ∈ Dᗮ` for every `x ∈ Dᗮ`, then `T x = 0`
> implies `T (R x) = 0`.
>
> **Adjoints** (`map_mem_orthogonal_of_adjoint`). If maps `R, R' : H → H` satisfy
> `⟪R x, y⟫ = ⟪x, R' y⟫` for all `x, y` and `R' y ∈ D` for every `y ∈ D`, then `R x ∈ Dᗮ` for
> every `x ∈ Dᗮ`.
>
> **Transfer of multiplier relations** (`IsPartialIsometry.ae_eq_smul_of_family`). Let `μ` be a
> measure on `Z` and `E` a complex inner product space, and let `T : H →L[ℂ] L²(μ; E)` be a
> partial isometry with initial space `D`, where `D` has an orthogonal projection and is
> contained in the closed complex span of a family `v : ι → H`. Let `A, A₀ : H →L[ℂ] H` map
> `Dᗮ` into `Dᗮ`, and let `c : Z → ℂ` be almost everywhere strongly measurable with
> `‖c z‖ ≤ C` almost everywhere. If `T (A (v i))` agrees `μ`-almost everywhere with
> `z ↦ c z • T (A₀ (v i)) z` for every `i`, then `T (A x)` agrees `μ`-almost everywhere with
> `z ↦ c z • T (A₀ x) z` for every `x ∈ H`.
>
> **Eigenvalue equations** (`IsPartialIsometry.ae_smul_eq_of_eigen`). Under the same
> hypotheses, if `A₀ x = x` and `A x = t • x`, then `c z • T x z = t • T x z` for `μ`-almost
> every `z`.
>
> **Realization** (`exists_isPartialIsometry_choleskyField`). Let `H` be a complex Hilbert
> space, `μ` a measure on `Z`, and `K : Z → PositiveKernel ℕ` a field of positive semidefinite
> kernels with measurable entries and integrable diagonal. If `f : ℕ → H` satisfies
> `⟪f i, f j⟫ = ∫ z, K z i j ∂μ` for all `i j`, there is a partial isometry
> `T : H →L[ℂ] L²(μ; ℓ²(ℕ))` with initial space the closed complex span of the `f n` and
> `T (f n) = choleskyField μ K _ _ n` for every `n`.
>
> **Multiplier relations from kernel rows** (`choleskyField_comp_ae_eq_smul`). Let `G` be a
> complex inner product space, `f : ℕ → G`, and `T : G → L²(μ; ℓ²(ℕ))` a map with
> `T (f n) = choleskyField μ K _ _ n` for every `n`. If `A, A₀ : G → G` satisfy `A (f n) = f i`
> and `A₀ (f n) = f i₀`, and `K z i j = conj (c z) * K z i₀ j` for every `j` and `μ`-almost
> every `z`, then `T (A (f n))` agrees `μ`-almost everywhere with `z ↦ c z • T (A₀ (f n)) z`.
>
> **Invariant Gram components** (`exists_invariantGramComponent`). Under the hypotheses of the
> realization statement, let `D` be the closed complex span of the `f n`. There is a bounded
> operator `T : H →L[ℂ] L²(μ; ℓ²(ℕ))` such that:
> `T (f n) = choleskyField μ K _ _ n` for every `n`; `T y ≠ 0` whenever `⟪v, y⟫ ≠ 0` for some
> `v ∈ D`; `T x = 0` implies `T (R x) = 0` for every map `R : H → H` preserving `Dᗮ`; and for
> `A, A₀ : H →L[ℂ] H` preserving `Dᗮ`, maps `σ, τ : ℕ → ℕ` with `A (f n) = f (σ n)` and
> `A₀ (f n) = f (τ n)`, and an almost everywhere strongly measurable, essentially bounded
> `c : Z → ℂ` with `K z (σ n) j = conj (c z) * K z (τ n) j` for every `n`, every `j` and
> `μ`-almost every `z` (the exceptional null set may depend on `n`), every `x` with
> `A₀ x = x` and `A x = t • x` satisfies `c z • T x z = t • T x z` for `μ`-almost every `z`.
>
> **Choice of a component** (`exists_mem_inner_ne_zero_of_le_closure_iSup`). Let `Q : ι →
> Submodule ℂ H` be subspaces and `P` a subspace with `P ≤ closure (⨆ c, Q c)`. If `⟪v, y⟫ ≠ 0`
> for some `v ∈ P`, then `⟪u, y⟫ ≠ 0` for some `c` and some `u ∈ Q c`.

The operator `A₀` allows relations that hold only on a subspace. For instance, if `A₀` is an
orthogonal projection onto the vectors fixed by a compact group and `A` is `A₀` followed by a
finite sum of translations, the eigenvalue equations apply to the fixed vectors `x`, for which
`A₀ x = x`. Taking `A₀` to be the identity recovers the setting of
`ae_eq_smul_of_mem_closure_span` in `Langlands.Analysis.GramFieldL2Realization`.

## Declarations

| Declaration | Content |
| --- | --- |
| `map_mem_orthogonal_of_adjoint` | adjoints, as above |
| `exists_mem_inner_ne_zero_of_le_closure_iSup` | choice of a component, as above |
| `ae_eq_smul_comp_of_mem_closure_span` | for `T : H →L[ℂ] L²(μ; E)`, `A, A₀ : H →L[ℂ] H` and `c` a.e. strongly measurable with `‖c z‖ ≤ C` a.e.: if `T (A (v i)) =ᵐ c • T (A₀ (v i))` for all `i`, then `T (A x) =ᵐ c • T (A₀ x)` for `x` in the closed complex span of the `v i` |
| `IsPartialIsometry D T` | structure: `norm_apply : ∀ x ∈ D, ‖T x‖ = ‖x‖` and `apply_eq_zero : ∀ x ∈ Dᗮ, T x = 0` |
| `IsPartialIsometry.apply_starProjection` | `T (D.starProjection x) = T x` when `D` has an orthogonal projection |
| `IsPartialIsometry.apply_eq_zero_iff` | kernel, as above |
| `IsPartialIsometry.apply_ne_zero` | nonvanishing, as above |
| `IsPartialIsometry.apply_map_eq_zero` | kernel invariance, as above |
| `IsPartialIsometry.ae_eq_smul_of_family` | transfer of multiplier relations, as above |
| `IsPartialIsometry.ae_smul_eq_of_eigen` | eigenvalue equations, as above |
| `exists_isPartialIsometry_choleskyField` | realization, as above |
| `choleskyField_comp_ae_eq_smul` | multiplier relations from kernel rows, as above |
| `exists_invariantGramComponent` | invariant Gram components, as above |

## Proof

*Kernel.* A partial isometry vanishes on `Dᗮ` by definition. Conversely, let `T x = 0` and put
`x_D = D.starProjection x`. Since `x - x_D ∈ Dᗮ`, `T x_D = T x = 0`
(`apply_starProjection`), and `‖x_D‖ = ‖T x_D‖ = 0` because `x_D ∈ D`. Hence the projection of
`x` to `D` vanishes, which means `x ∈ Dᗮ` (`Submodule.starProjection_apply_eq_zero_iff`).
Nonvanishing and kernel invariance follow: if `T y = 0` then `y ∈ Dᗮ` and `⟪v, y⟫ = 0` for
`v ∈ D`; if `T x = 0` then `x ∈ Dᗮ`, so `R x ∈ Dᗮ` and `T (R x) = 0`.

*Adjoints.* For `u ∈ D` and `x ∈ Dᗮ`, `⟪u, R x⟫` is the conjugate of
`⟪R x, u⟫ = ⟪x, R' u⟫ = 0`, since `R' u ∈ D`.

*Transfer of multiplier relations.* Let `M` be multiplication by `c` on `L²(μ; E)` (`mulL2` of
`Langlands.Analysis.GramFieldL2Realization`, applied to the class of `c` in `L^∞(μ)`). The
kernel of the bounded operator `T ∘ A - M ∘ T ∘ A₀` is closed and contains every `v i`, so it
contains their closed complex span; this is `ae_eq_smul_comp_of_mem_closure_span`. For an
arbitrary `x`, write `x = x_D + (x - x_D)`. Since `A` and `A₀` map `x - x_D ∈ Dᗮ` into `Dᗮ`,
where `T` vanishes, `T (A x) = T (A x_D)` and `T (A₀ x) = T (A₀ x_D)`. As `x_D ∈ D` lies in
the closed span of the `v i`, the relation for `x_D` gives the relation for `x`. For the
eigenvalue equations, substitute `A x = t • x` and `A₀ x = x` and use that the class of `t • T x`
is represented almost everywhere by `z ↦ t • T x z` (`Lp.coeFn_smul`).

*Realization.* `exists_gramFieldRealization` gives `T` with `T (f n)` the Cholesky fields,
isometric on the closed span `D` of the `f n` and zero on vectors orthogonal to every `f n`.
A vector of `Dᗮ` is orthogonal to every `f n ∈ D`, so `T` is a partial isometry with initial
space `D`. For the kernel rows, rewrite `A (f n) = f i` and `A₀ (f n) = f i₀` and apply
`choleskyField_ae_eq_smul`. `exists_invariantGramComponent` combines these with the
nonvanishing, kernel invariance and eigenvalue statements, with `v = f`; here `D` is closed in
the complete space `H` and so has an orthogonal projection.

*Choice of a component.* If `⟪u, y⟫ = 0` for all `u ∈ Q c` and all `c`, every `Q c` lies in
the closed subspace `(ℂ ∙ y)ᗮ`, hence so does the closure of `⨆ c, Q c`, and with it `P`; this
contradicts `⟪v, y⟫ ≠ 0` (`Submodule.mem_orthogonal_singleton_iff_inner_left`).

## Source and origin

The definition of a partial isometry follows Folland, *A Course in Abstract Harmonic Analysis*,
2nd ed., CRC Press, 2015, Appendix 1 ("A Hilbert Space Miscellany"), paragraph "Isometries and
Unitary Maps", printed p. 274 (PDF p. 287; `folland-2015-abstract-harmonic-analysis-second`): a
bounded operator `T` between Hilbert spaces is a partial isometry
if `‖Tu‖ = ‖u‖` whenever `u ⊥ N(T)`, where `N(T)` is the null space. When `D` has an orthogonal
projection, `IsPartialIsometry D T` says that `T` is a partial isometry in this sense with
`N(T) = Dᗮ` (`apply_eq_zero_iff`), so that `D` is the orthogonal complement of the null space.
The statement `map_mem_orthogonal_of_adjoint` abstracts Folland's Proposition 3.1, printed
p. 76 (PDF p. 89): if a closed subspace `M` is invariant under a unitary representation `π`
(`π(x) M ⊂ M` for all `x`), then so is `M^⊥`; the proof there uses `⟨π(x) v, u⟩ = ⟨v, π(x⁻¹) u⟩`, which is the adjoint
relation with `R = π(x)` and `R' = π(x⁻¹)`.

The intended application is the spectral decomposition of Mœglin–Waldspurger, *Le spectre
résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §II.3, printed p. 649 (PDF p. 46;
`moeglin-waldspurger-1989-residual-spectrum`). There a collection of planes
`{σV(p) ; p fixed, σ ∈ W(↑, p)}` is said to carry an orthogonal projection defined on `L²_χ`
"qui vaut `c_p A_{{p}}`", and the spectral decomposition of `L²_χ` is obtained from the fields of
Hilbert spaces completing the images of the class maps `A_{{p}}`. Theorem (ii) and the Corollary
on the same page identify `L²_χ` with the sum of the spaces `L_{{p}}` over the classes
`{p} ∈ p⁰`. In terms of this module, `D` stands for the image in `L²_χ` of one such orthogonal
projection, `T` for the corresponding partial isometry to a space of fields, `R` for right
translations, and `A` and `A₀` for Hecke operators and averaging over a compact subgroup;
`exists_mem_inner_ne_zero_of_le_closure_iSup` selects a class for a given vector. The module
proves only the abstract statements above. It does not formalize the sections, the class maps,
the spaces `L_{{p}}` or the invariance of the image of the projection under translations.
