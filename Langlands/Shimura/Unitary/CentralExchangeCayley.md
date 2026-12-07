# Tangent vectors and Cayley points through a central exchange splitting

Let `τ` be an involution of an algebra `B` over a field `S` (`AlgebraInvolution S B`), and
let `P : CentralExchangeSplitting τ Q` be a central exchange splitting (in
`CentralExchangeSplitting`). It consists of a central idempotent `e` with `τ e = 1 - e`, a
ring homomorphism `π : B → Q` and a multiplicative section `ψ` with `π ∘ ψ = id` and
`ψ ∘ π = e · -`. `P.similitudesEquiv` identifies the similitude group of `τ` with
`Qˣ × Sˣ`. At a split prime the chart of a unitary similitude group is such a splitting
(`chartSplitting`, in `KottwitzSplitChartPoints`), with `Q` the matrix algebras at the upper
places.

The module transports the tangent space at the identity and the Cayley points used by
`KottwitzOrbitalCentralizer` through the splitting. A tangent vector of the similitude group is
a pair `z = (Z, t) ∈ B × S` with `Z + τ Z = t`. Its half Cayley vector is
`halfVector z = (Z - t/2)/2`, and a Cayley point of `z` is a similitude `g` with
`g (1 - Y) = (1 + t/2)(1 + Y)` for `Y = halfVector z` and multiplier `(1 + t/2)²`, as in
`IsCayleyPoint`. Several results assume that `Q` is an `S`-algebra and that `π` maps scalars to
scalars (`hπ : ∀ s, π (algebraMap S B s) = algebraMap S Q s`).

## Results

**Components.**

- `involution_algebraMap`: `τ` fixes scalars.
- `eq_lift_add_involution_lift`: every `b` equals `ψ (π b) + τ (ψ (π (τ b)))`, because
  `ψ (π b) = e b` and `τ (ψ (π (τ b))) = τ (e τ b) = b (1 - e)`.
- `eq_of_projection_eq`: elements with the same images under `π` and `π ∘ τ` are equal.
- `isUnit_of_projection`: if `π b = u` and `π (τ b) = w` are units, then `b` is a unit with
  inverse `ψ u⁻¹ + τ (ψ w⁻¹)`. The cross terms vanish by `lift_mul_involution_lift` and
  `involution_lift_mul_lift`, and the diagonal terms give `e + (1 - e)`.
- `projection_smul`: under `hπ`, `π` is `S`-linear.
- `lift_add`: `ψ` is additive.

**Tangent vectors.**

- `projection_involution_of_tangent`: for a tangent vector, `π (τ Z) = t - π Z`.
- `tangent_eq_of_projection_eq`: two tangent vectors with the same projection `π Z` and the
  same `t` are equal.
- `tangentOfProjection q t = (ψ q + τ (ψ (t - q)), t)` is a tangent vector
  (`tangentOfProjection_tangent`) with projection `q` (`projection_tangentOfProjection`). For
  the tangent equation, additivity of `ψ` gives
  `Z + τ Z = ψ t + τ (ψ t) = e t + (1 - e) t = t`.

So `(Z, t) ↦ (π Z, t)` is a bijection from the tangent space onto `Q × S`.

**Centralizers.**

- `projection_mul_projection_involution`: for a similitude `x` with multiplier `ν`,
  `π x · π (τ x) = ν`.
- `commute_iff_projection`: a tangent vector `(Z, t)` commutes with a similitude `x`
  (`x Z = Z x`) exactly when `π Z` commutes with `π x`. For the converse, compare images under
  `π` and `π ∘ τ`. Here `π (τ x) = ν (π x)⁻¹` commutes with `π Z`, and `π (τ Z) = t - π Z`.

**Cayley points.**

- `involution_halfVector`: for a tangent vector, `τ Y = -Y` (characteristic zero).
- `projection_halfVector`: `π Y = (π Z - t/2)/2`.
- `projection_cayley_eq`: if `g (1 - Y) = (1 + t/2)(1 + Y)`, then
  `π g (1 - π Y) = (1 + t/2)(1 + π Y)`.
- `exists_similitude_cayley`: let `S` have characteristic zero and let `z` be a tangent vector.
  If `1 - π Y` and `1 + π Y` are units of `Q` and `1 + t/2 ≠ 0`, then `1 - Y` is a unit of `B`
  and some similitude `g` with multiplier `(1 + t/2)²` satisfies
  `g (1 - Y) = (1 + t/2)(1 + Y)`. The similitude is
  `P.similitudesEquiv.symm (q, (1 + t/2)²)` with
  `q = (1 + t/2)(1 + π Y)(1 - π Y)⁻¹`. The Cayley equation is checked under `π` and under
  `π ∘ τ`. Under `π ∘ τ` it becomes `(1 + π Y) ν q⁻¹ = (1 + t/2)(1 - π Y)`, which holds because
  `1 + π Y` and `1 - π Y` commute and `ν = (1 + t/2)²`. That `1 - Y` is a unit follows from
  `isUnit_of_projection`, since `τ (1 - Y) = 1 + Y`.

## Origin

These are the elementary properties of the decomposition `B = eB × (1 - e)B`, in which `τ`
exchanges the two factors. At a split place the similitude group is `GL(Q) × GL_1`, with the
Lie algebra `Q × S` and the Cayley chart computed in `Q`. They are used to compare the
Cayley-box normalization of centralizer Haar measures (`CentralizerTangentVolume`) with Haar
measures on the units of the centralizer algebra in `Q × S`.
