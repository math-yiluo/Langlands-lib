# The inputs of the Kummer, Gauss and Fourier formulas

The module `Langlands.Correspondence.Laumon.TameFourierInputs` splits
`Langlands.Henniart.Laumon.KummerGaussFourierStatement` (module
`Langlands.Correspondence.Laumon.TameFourier`) into independent inputs. It also states that
these inputs imply the whole statement. It states propositions and proves nothing.

The source is G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), Lemme (1.4.3.1) and Proposition (1.4.3.2),
p. 150. Throughout, `k` is a finite field, `ℓ ≠ char k` a prime, `n > 0`, `ζ₀ ∈ k` a primitive
`n`-th root of unity, `χ` a character of `μ_n(k) = ⟨ζ₀⟩ ≅ ℤ/n`, and `ψ` an additive character
of `k`. The objects are those of `TameFourier`: the Kummer line `kummerLine k ℓ n hζ₀ χ` on
`𝔾_m = A ∖ {0}`, the inclusion `j = puncturedLineInclusion k`, the origin
`i₀ = (fourierOrigin k).left`, and the Gauss line `gaussLine k ℓ n hζ₀ χ ψ` on `Spec k`.

## The statements

| Declaration | Content | Source |
| --- | --- | --- |
| `KummerLineBoundaryVanishingStatement` | for `χ ≠ 1`, `L i₀^* (R j_* K_χ)` is zero | Laumon, Lemme (1.4.3.1), p. 150 (proof by SGA 4½ *Sommes trig.* (4.20)) |
| `GaussLineRankStatement` | for `ψ ≠ 1`, `χ ≠ 1`, the pullback of the Gauss line to `Spec k̄` is the free module of rank one in degree `0` | Laumon, Proposition (1.4.3.2)(i), p. 150; SGA 4½ *Sommes trig.* (4.3)(i) |
| `KummerFourierTransformStatement` | for `ψ ≠ 1`, `χ ≠ 1`, `FTψ(j_! K_χ[1]) ≅ j_! K_{χ⁻¹}[1] ⊗ G(χ, ψ)` on `A'`, with the Gauss line pulled back to `A'` | Laumon, Proposition (1.4.3.2)(iii), p. 150 |
| `ArithmeticFourierPunctualStatement` | for `ψ ≠ 1`, `FTψ(δ₀) ≅ E_{A'}[1]` | Laumon, Théorème (1.4.2.1)(i), p. 149, first formula, at the point `0` |
| `ArithmeticFourierConstantStatement` | for `ψ ≠ 1`, `FTψ(E_A) ≅ δ_{0'}(-1)[-1]` | Laumon, Proposition (1.2.2.2), p. 142, for `S = Spec k`, `r = 1`, `L = E` |
| `KummerGaussFourierReductionStatement` | the five statements above imply `KummerGaussFourierStatement` | — |

The conclusions of the last four inputs are the corresponding clauses of
`KummerGaussFourierStatement`, word for word. The transforms are Laumon's arithmetic transform `boundedConstructibleArithmeticFourier`,
and its ambient form `ambientArithmeticFourier`, of `Langlands.Correspondence.Laumon.FourierRealization`.
So the isomorphisms are isomorphisms of arithmetic complexes, not only of their pullbacks to
`k̄`.

## The boundary vanishing and cleanliness

Laumon's Lemme (1.4.3.1) says that the canonical maps `j_! K_χ → j_* K_χ → R j_* K_χ` are
isomorphisms. The first input is stated as a vanishing at the origin, an equivalent form.
Write `M = R j_* K_χ`. In the open–closed triangle `j_! j^* M → M → i₀,* i₀^* M →` on `A`,
the restriction `j^* M` is `K_χ`, because `R j_*` is fully faithful for an open immersion. So
`L i₀^* M = 0` holds exactly when `j_! K_χ → R j_* K_χ` is an isomorphism. Geometrically,
`i₀^* M` computes the cohomology of the tame inertia group at `0`. That group acts on the
stalk of `K_χ` through the nontrivial character `χ`, so its invariants and coinvariants are
zero. The Kummer covering `t ↦ tⁿ` is totally ramified at `0`, and `n` is prime to `char k`
because `k` contains a primitive `n`-th root of unity.

## What is not an input

The first two clauses of `KummerGaussFourierStatement` say that `K_χ` and `K_{χ⁻¹}` are
bounded constructible complexes in degree `0`. They hold for every character `χ` and need no
input. The Kummer covering is finite, so the pushforward of the coefficients along it is
constructible, and the Kummer line is the image of an endomorphism of that pushforward.
