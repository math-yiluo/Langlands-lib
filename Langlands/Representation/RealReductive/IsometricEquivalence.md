# Transfer along isometric equivalences of Hilbert representations

Let `e : V ≃ₗᵢ[ℂ] W` be a linear isometric equivalence of complex Hilbert spaces that
intertwines two actions `π` and `ρ` of a group `G`: `e (π g x) = ρ g (e x)` for all `g`
and `x`. Then `π` and `ρ` are unitarily equivalent, and every notion of the real
reductive representation theory in the Library that depends only on the unitary
equivalence class carries over from `π` to `ρ`. The module proves this for the notions
that the definitions of temperedness, the discrete series and regular character functions
use. These are standard facts. Each proof conjugates by `e` and uses that `e` preserves
inner products.

## Declarations

- `hasTraceOn_of_linearIsometryEquiv`: if the integrated operator `π(f)` over a subgroup
  `H` with measure `μ` is trace class with trace `c`, the same holds for `ρ(f)`. The
  integrated operator of `ρ` is `e ∘ π(f) ∘ e⁻¹`. Its pointwise Bochner integral is
  obtained by applying `e` under the integral (`LinearIsometry.integral_comp_comm`). Its
  trace equals that of `π(f)` by `operatorTrace_conj` in
  `Langlands.TraceFormula.L2Factorization`. The two Hilbert spaces lie in the same
  universe, as that theorem requires.
- `map_mem_kFiniteVectors_of_linearIsometryEquiv`: `e` maps `K`-finite vectors of `π` to
  `K`-finite vectors of `ρ`, for any subgroup `K`. The span of the `K`-orbit of `e x` is
  the image under `e` of the span of the `K`-orbit of `x`, so it is finite-dimensional
  whenever the latter is.
- `isUnitaryOnZeroGroup_of_linearIsometryEquiv`: if `π` is unitary on the zero group
  `⁰G` of a real reductive group `R`, so is `ρ`. Inner products of `ρ` are inner products
  of `π` after applying `e⁻¹`.
- `hasLpCoefficients_of_linearIsometryEquiv`: `L^p` integrability on `⁰G` of the matrix
  coefficients of `K`-finite vectors passes from `π` to `ρ`. A coefficient
  `⟪x, ρ(g) y⟫` of `ρ` equals the coefficient `⟪e⁻¹ x, π(g) e⁻¹ y⟫` of `π`, and `e⁻¹`
  keeps vectors `K`-finite by the previous declaration applied to `e⁻¹`.
- `isTempered_of_linearIsometryEquiv` and `isDiscreteSeries_of_intertwiningLinearIsometryEquiv`:
  temperedness (`IsTempered`) and the discrete series condition (`IsDiscreteSeries`) are
  transported. Both are built from unitarity on `⁰G` and `L^p` coefficients.
- `isRegularCharacterFunction_of_linearIsometryEquiv`: a regular character function of `π`
  (`IsRegularCharacterFunction`) is one of `ρ`. Its continuity clause (continuity of `Θ` on
  the regular elements of `⁰G`) and its integrability clause (integrability of `f · Θ` for
  every test function `f`) do not involve the representation and carry over unchanged; its
  trace clause transfers by the first declaration.
