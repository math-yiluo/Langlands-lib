# Finite class decompositions of Gram-integral realizations

Module `Langlands.Analysis.GramFieldClassComponent` splits the `L²` realization of
`Langlands.Analysis.GramFieldL2Realization` into finitely many classes and proves two facts
about the class components: a vector not orthogonal to the realized subspace has a nonzero
component, and the kernel of one component is invariant under an operator that commutes with
suitable multipliers.

Let `H` be a complex inner product space, `D` a subspace of `H`, `κ` a finite type and
`T c : H →L[ℂ] G c` (`c : κ`) bounded operators into complex inner product spaces. The family
is a *class decomposition* of `D` (`IsClassDecomposition D T`) if

> `∑ c, ‖T c x‖ ^ 2 = ‖x‖ ^ 2` for every `x ∈ D`, and `T c x = 0` for every `x ∈ Dᗮ` and every
> `c`.

The module proves:

> **Partial isometries** (`exists_partialIsometry_of_inner_eq`). Let `H` and `G` be complex
> Hilbert spaces and `f : ι → H`, `g : ι → G` families with `⟪g i, g j⟫ = ⟪f i, f j⟫` for all
> `i j`. There is a bounded operator `T : H →L[ℂ] G` with `T (f i) = g i` for all `i`,
> `‖T x‖ = ‖x‖` for `x` in the closed complex span of the `f i`, and `T x = 0` whenever
> `⟪f i, x⟫ = 0` for all `i`.
>
> **Finite class realization** (`exists_classDecomposition_choleskyField`). Let `H` be a
> complex Hilbert space, `κ` finite, and for each `c : κ` let `μ c` be a measure on a measurable
> space `Z c` and `K c : Z c → PositiveKernel ℕ` a field of positive semidefinite kernels with
> measurable entries and integrable diagonal. If `f : ℕ → H` satisfies
> `⟪f i, f j⟫ = ∑ c, ∫ z, K c z i j ∂μ c` for all `i j`, there are bounded operators
> `T c : H →L[ℂ] L²(μ c; ℓ²(ℕ))` forming a class decomposition of the closed complex span of
> the `f n`, with `T c (f n) = choleskyField (μ c) (K c) _ _ n` for all `c` and `n`.
>
> **Nonvanishing** (`IsClassDecomposition.exists_ne_zero`). If `D` has an orthogonal projection
> (for instance, `D` is closed in a complete space), `v ∈ D` and `⟪v, y⟫ ≠ 0`, then `T c y ≠ 0`
> for some `c`.
>
> **Kernel invariance** (`IsClassDecomposition.apply_eq_zero_of_multipliers`). Let `D` have an
> orthogonal projection and let the target spaces be `L²(μ c; E)` for a complex inner product
> space `E`. Let `R : H →L[ℂ] H` satisfy `R D ⊆ D` and `R Dᗮ ⊆ Dᗮ`. Let `M k : H →L[ℂ] H`
> (`k : ℕ`) satisfy `M k D ⊆ D`, `M k (R x) = R (M k x)` for `x ∈ D`, and
> `T c (M k x) = h k c • T c x` `μ c`-almost everywhere for `x ∈ D`. Suppose that the functions
> `h k c : Z c → ℂ` are almost everywhere strongly measurable, that `‖h k c z‖ ≤ C` almost
> everywhere for one constant `C`, and that `h k c z` tends to `1` if `c = c₀` and to `0` if
> `c ≠ c₀`, for almost every `z`. Then `T c₀ x = 0` implies `T c₀ (R x) = 0`, for every
> `x ∈ H`.

The multipliers `M k` are not assumed to converge to an operator: the proof uses only the
limits of the norms of `M k` applied to two vectors. For instance, a bounded operator `P` with
`P D ⊆ D`, `P (R x) = R (P x)` for `x ∈ D`, and, for `x ∈ D`, `T c₀ (P x) = T c₀ x` and
`T c (P x) = 0` for `c ≠ c₀`, gives the constant sequence `M k = P` with `h k c` the constant
function `1` for `c = c₀` and `0` otherwise.

## Source and origin

The statements are derived abstract forms of the last step of the spectral decomposition in
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §II.3, printed
p. 649 (PDF p. 46; `moeglin-waldspurger-1989-residual-spectrum`). The inputs are sections in
the space `𝐈(ρ)`, written with a bold `I` in the source: by §II.1, printed p. 644 (PDF p. 41),
it consists of the holomorphic, Paley–Wiener, `K`-finite functions `φ : X(M) → I(ρ)` for an
inducing triple `(M, V, ρ)`. Below, `A_{{p}}` and `L_{{p}}` denote the class map and the class
space of a class `{p}`, and `A_q` the map giving the coordinate of index `q ∈ {p}`. For each class
`{p} ∈ p⁰` and `φ ∈ 𝐈(ρ)`, the class map collects the coordinates,
`A_{{p}} φ = {A_q φ ; q ∈ {p}}`, and takes values in `L_{{p}}`. For a second triple
`(M', V', ρ')`, the class map `A'_{{p}}` on `𝐈(ρ')` is formed in the same way from the maps
`A'_q` of that triple. Theorem (i) gives, for `φ ∈ 𝐈(ρ)` and `φ' ∈ 𝐈(ρ')`, the finite sum
`⟨φ', φ⟩ = ∑_{{p} ∈ p⁰} ⟪A'_{{p}} φ', A_{{p}} φ⟫`; the display of the theorem writes the
first argument without the prime. The text states that a collection of planes
`{σV(p) ; p fixed, σ ∈ W(↑, p)}` carries an orthogonal projection defined on `L²_χ` "qui vaut
`c_p A_{{p}}`", and that the spectral decomposition of `L²_χ` is obtained from the fields of
Hilbert spaces completing the images of the class maps `A_{{p}}`. Theorem (ii) and the
Corollary then identify `L²_χ` with `⊕_{{p} ∈ p⁰} L_{{p}}`. In this module the classes are the
elements of the finite type `κ`. The fibres of class `c` are realized inside `ℓ²(ℕ)` by the
Cholesky fields of `GramFieldL2Realization`, and the finite sum of integrals is the hypothesis
of `exists_classDecomposition_choleskyField`. The module does not formalize the sections
`𝐈(ρ)`, the maps `A_{{p}}`, the spaces `L_{{p}}` or pseudo-Eisenstein series.

The multipliers of the kernel invariance statement follow Langlands, *On the Functional
Equations Satisfied by Eisenstein Series*, Lecture Notes in Mathematics 544, Springer, 1976, §6,
pp. 94–95 of the retained retypeset copy (PDF pp. 98–99;
`langlands-1976-functional-equations-eisenstein-series`).
There, bounded analytic functions `f_i` of the spectral parameter with
`f_j(sH^{(i)}) = f_i(H^{(i)})` for all `s ∈ Ω(a^{(i)}, a^{(j)})` define bounded operators `λ(f)`
on `L({P}, {V}, W)`, and the resolvent of the quadratic parameter is obtained this way. The
hypotheses on the `h k c` describe abstractly a sequence of such multipliers converging boundedly
almost everywhere to the indicator of the class `c₀`. This module does not construct such
multipliers.

## Declarations

| Declaration | Content |
| --- | --- |
| `exists_partialIsometry_of_inner_eq` | partial isometry from equal Gram matrices, as above (`H`, `G` complete) |
| `IsClassDecomposition D T` | structure: `sum_norm_sq : ∀ x ∈ D, ∑ c, ‖T c x‖ ^ 2 = ‖x‖ ^ 2` and `apply_eq_zero : ∀ x ∈ Dᗮ, ∀ c, T c x = 0` |
| `IsClassDecomposition.norm_apply_le` | `‖T c x‖ ≤ ‖x‖` for `x ∈ D` |
| `IsClassDecomposition.eq_zero_of_forall_apply_eq_zero` | `x ∈ D` and `T c x = 0` for all `c` imply `x = 0` |
| `IsClassDecomposition.apply_starProjection` | `T c (D.starProjection x) = T c x` when `D` has an orthogonal projection |
| `IsClassDecomposition.exists_ne_zero` | nonvanishing, as above |
| `norm_sq_eq_integral_norm_sq` | `‖g‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 ∂μ` for `g ∈ L²(μ; E)` |
| `norm_sq_eq_integral_of_ae_eq_smul` | if `g'` agrees a.e. with `z ↦ h z • g z`, then `‖g'‖ ^ 2 = ∫ z, ‖h z‖ ^ 2 * ‖g z‖ ^ 2 ∂μ` |
| `tendsto_integral_norm_sq_mul` | for `g ∈ L²(μ; E)` and a.e. strongly measurable `h k` with `‖h k z‖ ≤ C` a.e. and `h k z → h' z` a.e., `∫ ‖h k z‖ ^ 2 * ‖g z‖ ^ 2 ∂μ → ∫ ‖h' z‖ ^ 2 * ‖g z‖ ^ 2 ∂μ` |
| `IsClassDecomposition.apply_eq_zero_of_multipliers` | kernel invariance, as above |
| `exists_classDecomposition_choleskyField` | finite class realization, as above |

## Proof

*Partial isometries.* The proof of `exists_gramFieldRealization` applies with the family `g`
in place of the Cholesky fields. The set of pairs `(f i, g i)` has equal inner products in both
coordinates. `exists_continuousLinearMap_of_inner_eq` (module
`Langlands.Analysis.InnerProductGraphExtension`) gives a bounded `T₁` with `T₁ (f i) = g i`, and
`inner_snd_eq_inner_fst_of_mem_span` shows that `T₁` preserves norms on the span of the `f i`,
hence by continuity on its closure `D`. The operator `T = T₁ ∘ P_D`, with `P_D` the orthogonal
projection onto `D`, keeps these values and vanishes on `Dᗮ`. A vector orthogonal to every
`f i` lies in `Dᗮ` (`Submodule.orthogonal_closure`).

*Elementary consequences.* `norm_apply_le` bounds one summand of `∑ c, ‖T c x‖ ^ 2` by the sum.
If all components of `x ∈ D` vanish, the sum is `0 = ‖x‖ ^ 2`. Since
`x - D.starProjection x ∈ Dᗮ`, every component of this difference vanishes, which is
`apply_starProjection`. For `exists_ne_zero`, if all components of `y` vanished, all components
of `D.starProjection y ∈ D` would vanish, so `D.starProjection y = 0` and `y ∈ Dᗮ`,
contradicting `⟪v, y⟫ ≠ 0`.

*Norms in `L²`.* `‖g‖ ^ 2` is the real part of `⟪g, g⟫ = ∫ z, ⟪g z, g z⟫ ∂μ` (`L2.inner_def`);
`integral_re` moves the real part inside. For `tendsto_integral_norm_sq_mul` the integrands are
dominated by `C ^ 2 * ‖g z‖ ^ 2`, which is integrable because `g` is square integrable, and they
converge almost everywhere by continuity of the norm. Dominated convergence
(`tendsto_integral_of_dominated_convergence`) gives the limit.

*Kernel invariance.* Write `x = x_D + (x - x_D)` with `x_D = D.starProjection x`. By
`apply_starProjection`, `T c₀ x_D = T c₀ x = 0`. For `w ∈ D`, `M k w ∈ D`, so

`‖M k w‖ ^ 2 = ∑ c, ‖T c (M k w)‖ ^ 2 = ∑ c, ∫ z, ‖h k c z‖ ^ 2 * ‖T c w z‖ ^ 2 ∂(μ c)`.

For `w = x_D`, dominated convergence sends the summand of class `c` to
`∫ z, ‖[c = c₀]‖ ^ 2 * ‖T c x_D z‖ ^ 2 ∂(μ c)`, where `[c = c₀]` is `1` if `c = c₀` and `0`
otherwise. This is `0` for `c ≠ c₀`, and also for `c = c₀` because `T c₀ x_D = 0`. Hence
`‖M k x_D‖ → 0`. Put `u = T c₀ (R x_D)`; here `R x_D ∈ D`. On one hand,
`‖T c₀ (M k (R x_D))‖ ^ 2 = ∫ z, ‖h k c₀ z‖ ^ 2 * ‖u z‖ ^ 2 ∂(μ c₀)`, which tends to
`∫ z, ‖u z‖ ^ 2 ∂(μ c₀) = ‖u‖ ^ 2`. On the other hand, `M k (R x_D) = R (M k x_D)` lies in `D`, so
`‖T c₀ (M k (R x_D))‖ ≤ ‖R (M k x_D)‖ ≤ ‖R‖ ‖M k x_D‖ → 0`. Uniqueness of limits gives
`‖u‖ = 0`. Finally `R (x - x_D) ∈ Dᗮ`, so `T c₀ (R (x - x_D)) = 0` and
`T c₀ (R x) = u + 0 = 0`.

*Finite class realization.* Let `G` be the finite `L²` product
`PiLp 2 (fun c => L²(μ c; ℓ²(ℕ)))` and `g n` the vector with components
`choleskyField (μ c) (K c) _ _ n`. By `PiLp.inner_apply` and `inner_choleskyField`,
`⟪g i, g j⟫ = ∑ c, ∫ K c z i j ∂(μ c) = ⟪f i, f j⟫`. The partial isometry `T` from
`exists_partialIsometry_of_inner_eq`, followed by the coordinate projections `PiLp.proj`, gives
the operators `T c`. The sum of squared component norms is `‖T x‖ ^ 2` (`PiLp.norm_sq_eq_of_L2`),
which equals `‖x‖ ^ 2` on the closed span. A vector of the orthogonal complement of the closed
span is orthogonal to every `f n`, so `T` and all `T c` vanish on it.
