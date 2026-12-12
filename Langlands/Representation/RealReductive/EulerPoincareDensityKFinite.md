# The Euler–Poincaré density is a `K`-finite density

Module: `Langlands.Representation.RealReductive.EulerPoincareDensityKFinite`, namespace
`Langlands.RealReductive`.

Let `F` be a finite-dimensional Hilbert representation of `G`. Its Euler–Poincaré density
(`RealReductiveGroup.eulerPoincareDensity`, module `EulerPoincareMeasure`) is

`h(g) = tr F(g) · det(1 − P ∘ Ad(g⁻¹) ∘ ι)` on `𝔭_ℂ`,

where `ι : 𝔭_ℂ → 𝔤_ℂ` is the inclusion and `P : 𝔤_ℂ → 𝔭_ℂ` the projection along `𝔨_ℂ`. On
`K`, the measure `h dk` is the Euler–Poincaré measure of Clozel–Delorme and Labesse. The
Euler–Poincaré principle (`EulerPoincarePrincipleStatement`) says that its traces are the
Euler–Poincaré numbers `ep(𝔤, K; π ⊗ F)`.

**Theorem** (`RealReductiveGroup.isKFiniteDensity_eulerPoincareDensity`). `h` is a `K`-finite
density (`IsKFiniteDensity`, module `KFiniteDistributionAlgebra`):

1. the restriction of `h` to `K` is continuous; and
2. the functions `x ↦ h(k x)` on `K`, for `k ∈ K`, span a finitely generated (equivalently
   finite-dimensional) space.

This makes `h dk` an element of the algebra of `K`-finite distributions
(`RealReductiveGroup.densityOperator_mem_kFiniteDistributionAlgebra`, module
`CasimirMultiplierTrace`), the algebra on which the Casimir multipliers of
`KFiniteMultiplierStatement` act.

## Proof

Fix a basis `b` of `𝔭_ℂ`. For `k, x ∈ G` (`eulerPoincareDensity_mul_eq`),

`h(k x) = tr(F(k) F(x)) · det(δ_{ij} − b_i^*(P(Ad(x⁻¹) Ad(k⁻¹) b_j)))`.

- *Continuity.* `x ↦ tr F(x)` is continuous: `F` is jointly continuous and the trace is a
  linear map on a finite-dimensional space. Each matrix entry `x ↦ b_i^*(P(Ad(x⁻¹) b_j))` is
  continuous (`continuous_apply_complexAdjoint`), so the determinant is continuous too.
- *Finiteness.* Let `n = dim 𝔭_ℂ`. As functions of `x ∈ K`, the trace factor `x ↦ tr(F(k) F(x))` lies in the
  space `C` of the functions `x ↦ ψ(F(x))`, `ψ` a linear functional on `End F`. Each matrix
  entry lies in the space `D` spanned by the constants and the functions
  `x ↦ ψ(Ad(x⁻¹))`, `ψ` a linear functional on `End 𝔤_ℂ`. Both `C` and `D` are images of
  finite-dimensional dual spaces (`dualComp`, `fg_range_dualComp`), so both are finitely
  generated. The determinant of an `n × n` matrix with entries in `D` lies in the power
  `D^n` (`det_mem_pow`, from `prod_mem_pow`). So every function
  `x ↦ h(k x)` lies in the finitely generated product `C · D^n`, which does not depend on `k`.

## Auxiliary declarations

- `dualComp Φ`: the linear map `ψ ↦ (x ↦ ψ(Φ x))` from the dual of `M` to functions on `X`.
  `dualComp_apply` evaluates it.
- `fg_range_dualComp Φ`: for `M` finite-dimensional, its range is finitely generated.
- `prod_mem_pow D`: in a commutative `ℂ`-algebra, a product over a finite set `s` of
  elements of a submodule `D` lies in `D ^ |s|`.
- `det_mem_pow D`: the determinant of an `n × n` matrix with entries in `D` lies in
  `D ^ n`.
