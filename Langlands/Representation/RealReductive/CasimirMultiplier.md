# Casimir forms, Casimir multipliers and the sets `K · exp(𝔭_r)`

Module `Langlands.Representation.RealReductive.CasimirMultiplier`, namespace
`Langlands.RealReductive`. It defines the data of the multipliers of the entry S11.0 of the
design note `notes/representation/real-reductive-groups-design.md` (`KFiniteMultiplierStatement`):
the even test functions on `ℝ` that define them, their transforms, the invariant forms `B` whose
Casimir elements they use, the bases adapted to `B`, and the bi-`K`-invariant sets
`K · exp(𝔭_r)` that bound their supports. It proves one theorem, which relates the Casimir
element `R.casimir Y s` of the Library to the form of `R.dagger`.

## Casimir multipliers

- `CasimirMultiplier`: a function `h = profile : ℝ → ℂ`, smooth (`ContDiff ℝ ∞`), even, with
  support in `[−r, r]` for its `radius r ≥ 0`.
- `CasimirMultiplier.transform α w = ∫ h(x) e^{√w x} dx`, `√w` the principal square root
  (`w ^ (1/2 : ℂ)`). The Fourier–Laplace transform `ĥ(z) = ∫ h(x) e^{z x} dx` is entire and
  even, because `h` is even, so its value at `√w` does not depend on the square root chosen;
  expanding `cosh(z x)` gives `ĥ(z) = ∑_m z^{2m} ∫ h(x) x^{2m} dx / (2m)!`, so
  `H_h(w) = transform α w` is the entire function with `H_h(z²) = ĥ(z)`.

The multiplier `α` assigns to an infinitesimal character `χ` (an algebra character of the
centre `R.envelopingCenter` of `U(𝔤_ℂ)`) the number `α̂(χ) = H_h(χ(Ω))`, `Ω` the Casimir element
of a form `B` below; its radius is `r`. The statement `KFiniteMultiplierStatement` writes
`α̂(χ)` as `α.transform (χ ⟨Ω, hΩ⟩)` with `hΩ : Ω ∈ R.envelopingCenter`. Under the
Harish-Chandra isomorphism `χ_ν(Ω) = ⟨ν, ν⟩ − ⟨ρ, ρ⟩`, so `α̂` is the `W`-invariant
Paley–Wiener function `ν ↦ H_h(⟨ν, ν⟩ − ⟨ρ, ρ⟩)`, of the same radius, in Arthur's family
(Arthur 1983, §III.4; the design note, item S11.0, gives the bound on `Re √(⟨ν, ν⟩ − ⟨ρ, ρ⟩)`).

## Invariant forms of Cartan type

For `R : RealReductiveGroup 𝔸 G`, with real Lie algebra `𝔤 = R.lieAlgebra ⊆ 𝔸`, Cartan
decomposition `𝔤 = 𝔨 ⊕ 𝔭` (`R.realKAlgebra`, `R.pSpace`) and adjoint action `R.adjoint`:

- `RealReductiveGroup.CasimirForm R`: a symmetric bilinear form `B` on `𝔤` (over `ℝ`), invariant
  under `Ad(G)`, negative definite on `𝔨` and positive definite on `𝔭`: the conditions of the
  design note, item S11.0. No orthogonality of `𝔨` and `𝔭` is required. Nondegeneracy follows:
  the positive index of `B` is at least `dim 𝔭` and its negative index at least `dim 𝔨`, so
  its signature is `(dim 𝔭, dim 𝔨)`. For example, on `𝔤 = Lie(ℂ^×) = ℝ X ⊕ ℝ Y` with
  `X = 1 ∈ 𝔭` and `Y = i ∈ 𝔨` (the adjoint action is trivial), the form with `B(X, X) = 1`,
  `B(Y, Y) = −1` and `B(X, Y) = 1` is a Casimir form. Knapp's reductive data
  `(G, K, Θ, B)` (Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., §VII.2) give Casimir
  forms that are in addition `Θ`-invariant, so that `𝔨 ⊥ 𝔭`; the form
  `involutionInvariantForm R.dagger` below is of that kind.
- `CasimirForm.IsAdaptedBasis B Y s`: `B(Yₐ, Y_b) = sₐ δₐ_b` with `sₐ² = 1`. Then the dual basis
  is `Yᵃ = sₐ Yₐ`, and `Ω_B = ∑ₐ Yₐ Yᵃ = ∑ₐ sₐ Yₐ²` is the Library's `R.casimir Y s` (module
  `Langlands.Representation.RealReductive.CasimirElement`).
- `CasimirForm.isAdaptedBasis_of_lieTraceForm` (theorem): if `B` equals the form
  `β(X, Y) = Tr(L_{X Y}) + Tr(L_{Y† X†})` (`involutionInvariantForm R.dagger`), then every
  basis `Y` orthonormal for the trace form `R.lieTraceForm` with `Yₐ† = sₐ Yₐ` and `sₐ² = 1`
  (the hypotheses of `casimir_mem_envelopingCenter`) is adapted to `B` with the signs `s`. The
  proof is `lieTraceForm(Yₐ, Y_b) = sₐ β(Yₐ, Y_b)` (`involutionTraceForm_eq_mul_invariantForm`)
  and `sₐ² = 1`. So the Library's Casimir element `R.casimir Y s` is `Ω_B` for this `B`.
- `cartanTube R B r = K · exp(𝔭_r)`: the elements `k exp(X)` with `k ∈ K`, `X ∈ 𝔭` and
  `B(X, X) ≤ r²`. It is bi-`K`-invariant, since `Ad(K)` preserves `𝔭` and `B`.

## Examples

- `G = ℝ^×` (`𝔸 = ℝ`, `†` the identity): `𝔤 = 𝔭 = ℝ`, `𝔨 = 0`. The form of `†` is
  `β(x, y) = 2 x y`, so `Y₁ = 1/√2`, `s₁ = 1` and `Ω = X² / 2` for the basis `X = 1`. On the
  character `x ↦ |x|^ν`, `X` acts by `ν` and `Ω` by `ν² / 2`, and
  `α̂ = H_h(ν² / 2) = ĥ(ν / √2)`. The set `K · exp(𝔭_r)` is `{x : |log |x|| ≤ r / √2}`.
- `G = ℂ^×` (`𝔸 = ℂ` over `ℝ`, `†` complex conjugation): `𝔭 = ℝ`, `𝔨 = iℝ`,
  `β(x, y) = 4 Re(x y)`, positive on `𝔭` and negative on `𝔨`. With `Y = (1/2, i/2)` and
  `s = (1, −1)`, `Ω = (X_𝔭² − X_𝔨²) / 4` for `X_𝔭 = 1`, `X_𝔨 = i`. On the character
  `z ↦ |z|^ν (z / |z|)^n`, `X_𝔭` acts by `ν` and `X_𝔨` by `i n`, so `Ω` acts by
  `(ν² + n²) / 4`. The set `K · exp(𝔭_r)` is `{z : |log |z|| ≤ r / 2}`.

## Sources

- J. Arthur, *A Paley–Wiener theorem for real reductive groups*, Acta Math. 150 (1983),
  §III.4: the Paley–Wiener theorem, Theorem III.4.1, p. 85, and the multipliers, Theorem
  III.4.2, pp. 86–88.
- J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
  Proposition 4, p. 611.
- A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser, 2002, §VII.2 (the
  form `B` of a reductive group).
