# The derived action on the smooth vectors of a Fréchet representation

Module `Langlands.Representation.RealReductive.SmoothVectorsLie`, namespace
`Langlands.RealReductive`.

Let `R : RealReductiveGroup 𝔸 G`, with Lie algebra `𝔤 = R.lieAlgebra`, and let `π` be a
Fréchet representation of `G` on `V = π.Space`. Write `V^∞ = smoothVectorsFrechet R π` and
`dπ(X) v = lieDerivativeFrechet R π X v`, the limit of the difference quotients
`t⁻¹ (π(exp tX) v - v)`. A vector is smooth when all iterated derivatives
`dπ(X₁)(⋯ dπ(Xₖ) v)` exist and have continuous orbit maps (`mem_smoothVectorsFrechet_iff`).

## Results

- `FrechetRepresentation.instSeparatingDual`: continuous complex linear forms separate the
  points of `V`. It is the geometric Hahn–Banach theorem
  `RCLike.geometric_hahn_banach_point_point` for the locally convex carrier.
- `lieDerivativeFrechet_mem`: `dπ(X)` maps `V^∞` into `V^∞`;
  `hasLieDerivativeFrechet_of_mem`, `continuous_action_of_mem`: at `v ∈ V^∞` the derivative
  exists and the orbit map is continuous.
- `lieDerivativeFrechet_add`, `lieDerivativeFrechet_smul`: `dπ(X)` is complex linear on `V^∞`.
- `HasLieDerivativeFrechet.action`, `action_lieDerivativeFrechet`: if `w = dπ(X) v` then
  `π(g) w = dπ(Ad(g) X) π(g) v`, with `Ad = R.adjoint`;
  `iteratedLieDerivativeFrechet_action` and `action_mem_smoothVectorsFrechet`: `V^∞` is
  `G`-stable (Knapp 1986, Proposition 3.11).
- `orbitCoefficientFrechet R π f v Xs` is the coefficient `g ↦ f(π(g) dπ(Xs) v)` of the word
  `Xs` and the continuous linear form `f`. `contMDiff_orbitCoefficientFrechet`: for
  `v ∈ V^∞` these coefficients are smooth for the exponential charts of `G`, and
  `exists_hasFDerivAt_orbitCoefficientFrechet`: `Z ↦ f(π(g exp Z) v)` has at `0` a derivative
  whose value at `X` is `f(π(g) dπ(X) v)`.
- `lieDerivativeFrechet_add_left`, `lieDerivativeFrechet_smul_left`, `lieDerivativeLinear`:
  for `v ∈ V^∞`, `X ↦ dπ(X) v` is real linear.
- `lieDerivativeFrechet_lie`: for `v ∈ V^∞`,
  `dπ(⁅X, Y⁆) v = dπ(X) dπ(Y) v - dπ(Y) dπ(X) v` (Knapp 1986, Proposition 3.9).
- `hasDerivAt_action_of_hasDerivAt_toUnits`: if `γ(0) = 1` and `t ↦ γ(t)` has derivative
  `Y ∈ 𝔤` at `0` in `𝔸`, then `t ↦ f(π(γ t) v)` has derivative `f(dπ(Y) v)` at `0`.

## Proof

**Algebra of the derivatives.** `dπ(Xs) dπ(X) v = dπ(Xs ++ [X]) v` by induction on the word
(`iteratedLieDerivativeFrechet_lieDerivativeFrechet`), so the conditions defining
`dπ(X) v ∈ V^∞` are among those for `v`. Difference quotients are additive and commute with
complex scalars, and limits in the Hausdorff space `V` are unique, which gives complex
linearity.

**Equivariance.** `exp (Ad(g) X) = g exp X g⁻¹` (`RealReductiveGroup.exp_adjoint_apply`, from
`NormedSpace.exp_units_conj` in `𝔸`). Hence the difference quotient of `π(g) v` along
`Ad(g) X` is `π(g)` applied to the difference quotient of `v` along `X`, and the continuity of
`π(g)` gives `HasLieDerivativeFrechet.action`. Induction on the word gives
`dπ(Xs) π(g) v = π(g) dπ(Ad(g⁻¹) Xs) v`; the orbit maps `h ↦ π(h g) w` are continuous, so
`π(g) v ∈ V^∞`.

**Smooth coefficients.** For `v ∈ V^∞` and a continuous linear form `f`, the coefficients
`orbitCoefficientFrechet R π f v Xs` are continuous, and
`s ↦ f(π(y exp (sX)) dπ(Xs) v)` has derivative `f(π(y) dπ(X :: Xs) v)` at `0`
(`HasLieDerivativeFrechet.hasDerivAt`: apply the continuous map `u ↦ f(π(y) u)` to the
difference quotients). So the family indexed by words, with `step X Xs = X :: Xs`, satisfies
the hypotheses of `RealReductiveGroup.contMDiff_of_hasDerivAt_exp` (module
`Langlands.Representation.RealReductive.OrbitDirectionalSmooth`), which gives smoothness, the
derivative in exponential coordinates, and real linearity of
`X ↦ f(π(g) dπ(X) v)` (`RealReductiveGroup.step_add`, `RealReductiveGroup.step_smul`). At
`g = 1`, and since continuous linear forms separate points, `X ↦ dπ(X) v` is real linear.

**Bracket.** The coefficient `F = orbitCoefficientFrechet R π f v []` is smooth, and by
`RealReductiveGroup.groupDirectionalValue_eq_of_hasDerivAt_exp` its invariant derivative
along `R.expChartLieEquiv Z` is the coefficient of the word `Z :: Xs`. The commutator of
invariant derivatives of a smooth function
(`Langlands.Geometry.Manifold.groupDirectionalValue_commutator_of_vectorFieldCommutator`, with
`Langlands.Geometry.Manifold.smoothVectorFieldCommutator_proof`) gives

`D_{⁅X', Y'⁆} F = D_{X'} D_{Y'} F - D_{Y'} D_{X'} F`

for `X' = R.expChartLieEquiv X` and `Y' = R.expChartLieEquiv Y`, and
`R.expChartLieEquiv` maps the commutator bracket of `𝔤 ⊆ 𝔸` to the bracket of the group's
Lie algebra. At `g = 1` this reads
`f(dπ(⁅X, Y⁆) v) = f(dπ(X) dπ(Y) v) - f(dπ(Y) dπ(X) v)` for every `f`.

**Curves through `1`.** The exponential chart at `1` turns the curve `γ` into a curve `c` in
`𝔤` with derivative `Y` at `0` (`RealReductiveGroup.hasDerivAt_expChart_one`), and
`γ(t) = exp (c t)` for `t` near `0` since `γ` is continuous at `0` and the chart's source is
open. The chain rule with the derivative of `Z ↦ f(π(exp Z) v)` at `0` gives the derivative
`f(dπ(Y) v)`.

## Sources and comparison

- A. W. Knapp, *Representation Theory of Semisimple Groups*, Princeton, 1986,
  `knapp-1986-representation-theory-semisimple-groups`: Proposition 3.9, printed pp. 53–54
  (the derivatives preserve the `C^∞` vectors and give a representation of `𝔤`), and
  Proposition 3.11, printed p. 54 (the `C^∞` vectors are stable under `G`, and
  `Φ(g) φ(D) Φ(g)⁻¹ = φ(Ad(g) D)`). Knapp works on Hilbert spaces, defines `C^∞` vectors by
  `C^∞` orbit maps and proves the bracket relation with second-order difference quotients.
  Here the carrier is a Fréchet space, smoothness is the Library's condition on iterated
  one-parameter derivatives, and the bracket relation comes from the smoothness of the scalar
  coefficients and the commutator of invariant derivatives.
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations
  of Reductive Groups*, 2nd ed., AMS, 2000, 0.2.3, printed p. 3 (`V^∞` is stable under `G`
  and carries the derived action of `𝔤`).
  `borel-wallach-2000-continuous-cohomology-2nd-ed`.
