# Exponential charts: the group law and the orbit map

Module `Langlands.Endoscopy.LieKernel.WeylExpChart`.

Setting: `F` is a nontrivially normed field (from `hasStrictFDerivAt_exp_comp` on: ultrametric,
characteristic zero), `Y` a normed space over `F`, `A` a complete normed `F`-algebra, `G` a
topological group, `e : OpenPartialHomeomorph Y G` a chart with `0 ∈ e.source` and `e 0 = 1`,
`ρ : G →* A` a homomorphism and `i : Y →L[F] A` a continuous linear topological embedding with
`ρ (e x) = exp (i x)` on `e.source`. This is the shape of an exponential chart of a `p`-adic group
read in a faithful matrix representation: `Y` is the Lie algebra, `i` its embedding into matrices,
`ρ` the representation of the group.

The module defines

- `law e p := e.symm (e p.1 * e p.2)`, the group law in the coordinates `Y`;
- `plus F : Y × Y →L[F] Y`, addition as a continuous linear map (`plus_apply`).

and proves

1. `hasStrictFDerivAt_exp_comp j`: `m ↦ exp (j m)` has strict derivative `j` at `0`, for every
   continuous linear `j : Y →L[F] A`.
2. `hasStrictFDerivAt_law`: `law e` has strict derivative `plus F` at `0`, and near `0`
   `e (law e p) = e p.1 * e p.2`. This is the first-order Baker–Campbell–Hausdorff statement
   `log (exp u exp v) = u + v + O(|(u, v)|²)`.
3. `eventually_map_inv`: near `0`, `m ∈ e.source` and `ρ (e m)⁻¹ = exp (-i m)`.
4. `hasStrictFDerivAt_orbit`: if `G` acts on `Y` with `i (g • y) = ρ g * i y * ρ g⁻¹` (the
   adjoint action read in `A`) and `d : Y →L[F] Y` satisfies
   `i (d m) = i z₀ * i m - i m * i z₀` (so `d` is the bracket `[z₀, ·]`), then the orbit map
   `(v, w) ↦ (e w)⁻¹ • v` on `Y × Y` has strict derivative `(v, w) ↦ v + d w` at `(z₀, 0)`.

Statement (4) is, in exponential coordinates, the differential of the orbit map
`β(g, X) = g⁻¹ X g` on `(T\G) × 𝔱` at `(1, X)` used for the Weyl integration formula on the Lie
algebra in R. E. Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras*, in
*Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4 (2005), §7.2,
(7.2.1)–(7.2.2), p. 422: it is `(Y, Z) ↦ [X, Y] + Z`, with determinant
`D(X) = det(ad X; 𝔤/𝔱)`, matching `(v, w) ↦ v + [z₀, w]` in (4) with `w` the coordinate along
`𝔤/𝔱`.

## Proofs

(1) The exponential series of `A` has positive radius of convergence
(`exponentialPositiveRadius`, from `Langlands.HarmonicAnalysis.UnitConjugation`), so `exp` has
strict derivative `1` at `0` (`hasStrictFDerivAt_exp_zero_of_radius_pos`), and the chain rule with
`j` gives `j`.

(2) Put `E x = ρ (e x)`; it agrees with `exp ∘ i` near `0`, so it has strict derivative `i` at
`0` by (1). The product `p ↦ e p.1 * e p.2` is continuous at `0` with value `1 ∈ e.target`, so
near `0` the chart inverts it: `e (law e p) = e p.1 * e p.2`. Then
`E (law e p) = E p.1 * E p.2` near `0`, and the right side has strict derivative
`i ∘ plus F` at `0` by the product rule (`E 0 = 1`). Since `i` is an embedding and `law e` is
continuous at `0`, `HasStrictFDerivAt.of_comp_of_isEmbedding` (Mathlib,
`Mathlib/Analysis/Calculus/FDeriv/OfCompLeft.lean`) transfers this to `law e` with
derivative `plus F`.

(3) Near `0`, `i m` and `-i m` lie in the ball of convergence of the exponential series
(`exponentialPositiveRadius`). Commuting exponentials multiply, so
`exp (-i m) * exp (i m) = exp 0 = 1`, and `exp (-i m)` is the inverse of `ρ (e m)`.

(4) Near `(z₀, 0)`, by the action hypothesis and (3),
`i ((e w)⁻¹ • v) = exp (-i w) * i v * exp (i w)`. The product rule shows that the right side
has strict derivative `(v, w) ↦ i v + (i z₀ * i w - i w * i z₀) = i (v + d w)` at `(z₀, 0)`. The
orbit map is continuous at `(z₀, 0)` because its composite with the embedding `i` is, and
`HasStrictFDerivAt.of_comp_of_isEmbedding` again gives the derivative `fst + d ∘ snd`.
