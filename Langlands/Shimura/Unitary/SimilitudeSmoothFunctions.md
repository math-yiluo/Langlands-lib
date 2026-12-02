# Smooth functions on the real similitude group and their right derivatives

The module `Langlands.Shimura.Unitary.SimilitudeSmoothFunctions` defines smoothness of complex
functions on the real points `σ(ℝ)` of the similitude group of an involution `σ` of a
`ℚ`-algebra `A`, and, for the Harris similitude group `GG` of
`CentralSimpleUnitaryData`, the right derivative

```text
(R_X f)(g) = d/dt f(g exp(tX)) |_{t = 0}      (X ∈ 𝔤),
```

with its basic properties: `R_X` preserves smoothness, is linear in `f` and in `X`, satisfies
`R_X R_Y − R_Y R_X = R_{[X, Y]}`, and is conjugated by right translation through the adjoint
action. These are the operators by which `𝔤` acts on automorphic forms (Borel–Jacquet 1979,
§1.3(c) and §4.2(c), printed pp. 190 and 195: `Z(𝔤)` acts through right derivatives); the
module `SimilitudeAdelicSmoothFunctions` assembles them into the actions of `𝔤_ℂ` and of the
centre of its enveloping algebra.

## Derivatives along linear vector fields

`SimilitudeCalculus.fieldDerivative F T` is the function `y ↦ DF(y)(T y)` on a real normed
space, for a continuous linear map `T`: the derivative of `F` along the linear vector field `T`.

- `contDiffOn_fieldDerivative`: if `F` is `C^∞` on an open set `Ω`, so is its derivative along
  `T`.
- `fieldDerivative_fieldDerivative`: the derivative along `S` of the derivative along `T` is
  `y ↦ DF(y)(T(S y)) + D²F(y)(S y, T y)`.
- `fieldDerivative_commutator`: by the symmetry of the second derivative (Mathlib's
  `ContDiffAt.isSymmSndFDerivAt`), the commutator of the two derivatives is the derivative of `F`
  along `T S − S T`.

## Smoothness on `σ(ℝ)`

A real point of the similitude group is a pair `g = (x, c)` of a unit `x` of `ℝ ⊗_ℚ A` and a
unit `c` of `ℝ` with `x x* = c`; `Points.realElement g` is its algebra coordinate `x`
(multiplicative: `Points.realElement_mul`). The map `g ↦ x` is injective when the scalar map
`ℝ → ℝ ⊗_ℚ A` is, since then `c` is determined by `x x* = c`. For linear coordinates
`c : ℝ ⊗_ℚ A ≃ₗ[ℝ] ℝ^d`:

- `AlgebraInvolution.IsSmoothIn c f`: near every point `g₀` there are an open set `Ω ⊆ ℝ^d`
  containing `c(x₀)` and a function `F` of class `C^∞` on `Ω` with `f(g) = F(c(x))` for every
  point `g = (x, c)` whose coordinate `c(x)` lies in `Ω`.
- `AlgebraInvolution.IsSmoothReal f`: `f` is smooth in every system of finite real linear
  coordinates `c : ℝ ⊗_ℚ A ≃ₗ[ℝ] ℝ^d`. `IsSmoothIn.of_coordinates` shows that smoothness in
  one system implies smoothness in any other (a change of linear coordinates is a linear
  isomorphism), so for any supplied system `c`, `isSmoothReal_iff_isSmoothIn` reduces
  `IsSmoothReal` to smoothness in `c`. When `A` is finite-dimensional over `ℚ`, such a system
  exists: `realLinearCoordinates A`, the coordinates of a chosen basis.

The definition is meant for finite-dimensional `A`. If `ℝ ⊗_ℚ A` has no finite linear
coordinate system, `IsSmoothReal` quantifies over an empty family and holds for every function.
For example, for `A = ℚ[X]` with the identity involution the real points are the pairs
`(r, r²)` with `r ∈ ℝ^×`, and every function on them, continuous or not, satisfies
`IsSmoothReal`. In the Harris use below, `A` is finite-dimensional over `ℚ`
(`CentralSimpleUnitaryData.finite_rat`), and the module `SimilitudeAdelicSmoothFunctions` fixes
the coordinates `D.realCoordinates` built from it.

Why this is smoothness on the Lie group `σ(ℝ)` when `A` is finite-dimensional over `ℚ` and
`ℝ → ℝ ⊗_ℚ A` is injective: then `c` is determined by `x` (it is `x x*`), so `g ↦ x`
identifies `σ(ℝ)` with the closed subset `{x ∈ (ℝ ⊗_ℚ A)^× : x x* ∈ ℝ^× · 1}`, a closed
subgroup of the units of the finite-dimensional real algebra `ℝ ⊗_ℚ A` and hence an embedded
submanifold; a function on an embedded submanifold is `C^∞` exactly when near each point it is
the restriction of a `C^∞` function on an open subset of the ambient space, which is the
condition above. This comparison with the manifold structure is standard and not formalized;
the module works with the condition itself.

Proved: constants, sums and scalar multiples of smooth functions are smooth
(`isSmoothIn_const`, `IsSmoothIn.add`, `IsSmoothIn.const_smul` and their `IsSmoothReal`
versions), and so is every right translate `g ↦ f(g k)` (`IsSmoothIn.comp_mul_right`), because
right multiplication by `k` is a linear map of `ℝ ⊗_ℚ A` (`coordinateRightMul`).

## The right derivative on the Harris similitude group

The variables are those of `CentralSimpleUnitaryData` (module
`Langlands.Shimura.Unitary.CMData`) together with Harris's charts
`C : HarrisSignatureCharts D.toSecondKindInvolution n Φ`; `σ = D.rationalInvolution`, `𝔤` is
`D.realLieAlgebra` and `exp` is `D.pointsExp C` (module
`Langlands.Shimura.Unitary.SimilitudeArchimedean`).

- `D.rightDerivative C X f` is `g ↦ d/dt f(g · exp(tX))|_{t = 0}`, Mathlib's `deriv` at `0`
  (which is `0` where the function of `t` is not differentiable).
- `hasDerivAt_of_localModel`: if `f(g) = F(c(x))` near `g = (x, c)` with `F` of class `C^∞` on
  an open set, then `t ↦ f(g exp(tX))` has derivative `DF(c(x))(c(x X))` at `0`. The proof uses
  `hasDerivAt_coordinates_mul_realExp`: the coordinates of `x exp(tX)` have derivative
  `c(x X)` at `0` (from `hasDerivAt_realExp_smul` in `SimilitudeArchimedean`).
- `rightDerivative_eq_fieldDerivative`: in such a local model, `R_X f` is the derivative of `F`
  along the linear vector field `y ↦ c(c⁻¹(y) X)`; hence `R_X` maps smooth functions to smooth
  functions (`isSmoothIn_rightDerivative`, `isSmoothReal_rightDerivative`).
- Linearity on smooth functions: `rightDerivative_add`, `rightDerivative_smul` (in `f`) and
  `rightDerivative_add_left`, `rightDerivative_smul_left` (in `X`, over `ℝ`).
- `rightDerivative_commutator`: `R_X (R_Y f) − R_Y (R_X f) = R_{[X, Y]} f` for smooth `f`,
  where `[X, Y] = X Y − Y X`. In a local model the left side is the commutator of the
  derivatives along `y ↦ c(c⁻¹(y) Y)` and `y ↦ c(c⁻¹(y) X)`, and `fieldDerivative_commutator`
  turns it into the derivative along `y ↦ c(c⁻¹(y)(X Y − Y X))`.
- `rightDerivative_comp_mul_right`: `(R_X f)(g k) = R_{Ad(k) X}(f(· k))(g)` for smooth `f`,
  that is, right translation by `k` carries `R_X` to `R_{Ad(k) X}`, where `Ad(k) X = k X k⁻¹` is
  `D.realAdjoint k X`.

These statements are proved in coordinates; no injectivity of `ℝ → ℝ ⊗_ℚ A` is used in the
proofs.

## Provenance

Smoothness on the archimedean factor and the action of `𝔤` by right derivatives are those of
Borel–Jacquet (1979, §1.3 and §4.1, printed pp. 190 and 194: a smooth function on `G(𝔸)` is
`C^∞` in the archimedean variable, and the centre `Z(𝔤)` acts on it by right derivatives).
Everything stated here is proved in the module; the description of smoothness through local
`C^∞` models on the ambient vector space is the standard description of smooth functions on an
embedded submanifold.
