# Local `L²` mass of radical-invariant functions in Iwasawa coordinates

Module `Langlands.Global.AdelicRadicalInvariantLeviMass`.

| Declaration | Kind |
| --- | --- |
| `StandardParabolicFamily.exists_lintegral_le_leviMass` | theorem |
| `RadicalInvariantLeviMassStatement` | definition (`Prop`) |
| `radicalInvariantLeviMass` | theorem, proves `RadicalInvariantLeviMassStatement` |

All declarations of the module are proved, using only the axioms `propext`, `Classical.choice`
and `Quot.sound`.

## Statement

Let `fam` be a compatible standard parabolic family of a group `G` over a number field `F`, `J`
a standard index, `P = P_J = M U` with `M = M_J`, `U = U_J`, and `K ⊆ G(𝔸)` a compact subgroup
with `P(𝔸) K = G(𝔸)` (`IsIwasawaCompact (fam.p J) K`). Write `ι = map F M G (l ≫ p)` and
`ι_U = map F U G (iU ≫ p)` for the adelic Levi and radical embeddings, and
`δ_P = fam.leviModulus J`, the Haar modulus of conjugation by `M(𝔸)` on `U(𝔸)`. Let
`S, Ω ⊆ G(𝔸)` be compact.

Then there are a compact `E ⊆ M(𝔸)` and `C ≥ 0` such that for every continuous `φ : G(𝔸) → ℂ`
with `φ(ι_U(u) w) = φ(w)` for all `u ∈ U(𝔸)`, `w ∈ G(𝔸)`, every norm-one Levi point
`x ∈ M(𝔸)¹` (`normOneSubgroup F M`) and every `g ∈ Ω`,

`∫_S |φ(ι(x) g s)|² ds ≤ C ∫_K ∫_E δ_P(e)⁻¹ |φ(ι(x e) k)|² de dk`.

The integrals are lower Lebesgue integrals of `‖·‖ₑ²`, with Mathlib's Haar measures on `G(𝔸)`
and `M(𝔸)` and the Haar probability `compactHaarProbability` on `K`. The set `E` and the
constant `C` depend on `S`, `Ω` and `K` only, not on `φ`, `x` or `g`.

`RadicalInvariantLeviMassStatement` quantifies this over all such data, and
`radicalInvariantLeviMass` proves it from the theorem.

## Proof

1. *A cutoff.* Urysohn's lemma (`exists_continuous_one_zero_of_isCompact`) gives a continuous,
   compactly supported `f : G(𝔸) → [0, 1]` with `f = 1` on `S`. Put `β = f`, viewed as a
   compactly supported continuous complex function.
2. *Radical kernels.* For the radical kernel
   `R(g, k, m) = ∫_{U(𝔸)} β(g⁻¹ ι_U(u) ι(m) k) du` (`radicalKernel`), the Library gives a compact
   `E ⊆ M(𝔸)` outside which `R(g, k, ·)` vanishes for `g ∈ Ω` and `k ∈ K`
   (`exists_compact_radicalKernel_support`). It also shows that `R` is jointly continuous
   (`continuous_radicalKernel`). Hence `‖R‖ ≤ R₀` on the compact set `Ω × K × E`.
3. *The Iwasawa identity.* Apply `exists_rightConvolution_eq_iwasawa`, the Iwasawa
   decomposition of a right convolution at a Levi translate, to `β` and the continuous
   `U(𝔸)`-invariant function `ψ = |φ|²`. With `y = ι(x) g` and the constant `c` of that theorem,
   it gives
   `∫ β(s) ψ(y s) ds = c ∫_K ∫_{M(𝔸)} δ_P(m)⁻¹ R(g, k, x⁻¹ m) ψ(ι(m) k) dm dk`.
4. *The left side.* The integrand `β(s) ψ(y s) = f(s) |φ(y s)|²` is real, nonnegative,
   continuous and compactly supported. So the absolute value of the left side of step 3 equals
   the lower integral of `f(s) |φ(y s)|²`, which is at least `∫_S |φ(y s)|² ds` because `f = 1`
   on `S`.
5. *The right side.* Bound the norm of the right side by the lower integral of the norm of the
   integrand (`enorm_integral_le_lintegral_enorm`, twice). Pointwise, the integrand vanishes
   unless `x⁻¹ m ∈ E`. In that case its norm is at most
   `R₀ δ_P(x⁻¹ m)⁻¹ |φ(ι(m) k)|²`, since `δ_P(m) = δ_P(x · x⁻¹ m) = δ_P(x⁻¹ m)` for the
   norm-one point `x` (`leviModulus_mul_normOne`). Left invariance of Haar measure on `M(𝔸)`
   (`lintegral_mul_left_eq_self`) replaces `m` by `x e`. This gives the bound with
   `C = c R₀`.

## Relation to the sources

The estimate is the local step of the standard argument that square-integrable automorphic forms
have tempered growth on Siegel sets. It controls the mass of a function on a small translate of a
point by its mass on the corresponding piece of `M(𝔸) × K`. The formula used is the Iwasawa
integration formula `∫_{G(𝔸)} = c ∫_K ∫_{M(𝔸)} ∫_{U(𝔸)} δ_P(m)⁻¹`
of Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series* (1995), I.1.13, in the form of the Library's `exists_rightConvolution_eq_iwasawa`.
This module states and proves only the estimate in Iwasawa coordinates. It does not fold the
right side onto a rational quotient.
