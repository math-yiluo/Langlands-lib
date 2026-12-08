# Exchanging two coordinate integrals of a covariant function

Module `Langlands.Representation.Archimedean.CoordinateIwasawaExchange`, namespace
`Langlands.Archimedean.CoordinateIwasawaExchange`. It is generic: `G` is a semigroup with a
measurable multiplication, and no group scheme or field appears.

## Setting

`G` is a semigroup with a measurable space structure in which multiplication is measurable
(`MeasurableMul₂ G`); `K`, `X`, `Y`, `Z` are measurable spaces.
`coordinatePoint κ b a ((k, x), z) = a(z) b(x) κ(k)` is the point of a coordinate system with a
compact-type factor `κ : K → G`, a radical-type factor `b : X → G` and a factor `a : Z → G` that
will carry a Levi or a Levi times a common radical. In every result below `κ`, `b`, `a` (and
`c : Y → G`) are measurable, so that `coordinatePoint κ b a` is measurable
(`measurable_coordinatePoint`).

## Results

- `eq_map_coordinatePoint`: let `μK`, `μX`, `μZ` be s-finite measures on `K`, `X`, `Z` and
  `c ∈ [0, ∞]`. If a measure `μG` satisfies the iterated formula
  `∫⁻ f dμG = c ∫⁻_Z ∫⁻_X ∫⁻_K f(a(z) b(x) κ(k))` for every measurable `f ≥ 0`, then
  `μG` is the image of `(c μK ⊗ μX) ⊗ μZ` under `coordinatePoint`. The proof compares the two
  sides on measurable `f` (`Measure.ext_of_lintegral`) and uses Tonelli's theorem twice.
- `lintegral_norm_mul_eq`, `integrable_mul_iff`, `integral_mul_eq`: let `ν` on `K × X` and `μZ`
  on `Z` be s-finite and let `μG` be the image of `ν ⊗ μZ` under `coordinatePoint κ b a`; let
  `ε : Z → ℝ≥0` and `β : G → ℝ≥0` be measurable with `∫⁻_Z ε(z) β(a(z) g) dz = 1` for every `g`,
  and let `Ψ : G → ℂ` be measurable with `Ψ(a(z) g) = ε(z) Ψ(g)`. Under these hypotheses:
  - `lintegral_norm_mul_eq`: `∫⁻_G ‖β Ψ‖ₑ dμG = ∫⁻_{K × X} ‖Ψ(b(x) κ(k))‖ₑ dν`, since the lower
    integral over `Z` of `‖β(a(z) b(x) κ(k)) Ψ(a(z) b(x) κ(k))‖ₑ =
    ε(z) β(a(z) b(x) κ(k)) ‖Ψ(b(x) κ(k))‖ₑ` is `‖Ψ(b(x) κ(k))‖ₑ`;
  - `integrable_mul_iff`: `β Ψ` is `μG`-integrable exactly when `(k, x) ↦ Ψ(b(x) κ(k))` is
    `ν`-integrable;
  - `integral_mul_eq`: if moreover `(k, x) ↦ Ψ(b(x) κ(k))` is `ν`-integrable, then
    `∫_G β Ψ dμG = ∫_{K × X} Ψ(b(x) κ(k)) dν` (Fubini on `(K × X) × Z`).
- `integral_exchange` (**main theorem**): under the same hypotheses on `ε`, `β` and `Ψ`, let two
  coordinate systems `a(z) b(x) κ(k)` and `a(z) c(y) κ(k)` with the same measurable `a` and
  measurable `b`, `c`, `κ` have the same image measure `μG`, that is
  `μG = (ν ⊗ μZ).map (coordinatePoint κ b a) = (ν' ⊗ μZ).map (coordinatePoint κ c a)` with
  s-finite `ν` on `K × X`, `ν'` on `K × Y` and `μZ`, and let `(k, x) ↦ Ψ(b(x) κ(k))` be
  `ν`-integrable. Then `(k, y) ↦ Ψ(c(y) κ(k))` is `ν'`-integrable and
  `∫_{K × X} Ψ(b(x) κ(k)) dν = ∫_{K × Y} Ψ(c(y) κ(k)) dν'`: both sides equal `∫_G β Ψ dμG`.
