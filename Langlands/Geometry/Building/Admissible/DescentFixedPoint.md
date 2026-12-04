# A coefficient-fixed admissible map over the maximal unramified extension

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, Corollary 14.7.2 finds an admissible
embedding over `K` fixed by `Γ = Gal(K/F)`. It applies the fixed point theorem for bounded
isometric actions (Corollary 1.1.19) to the space of admissible embeddings with its evaluation
metric (Proposition 14.7.1). This module proves that step in the form used for Corollary 14.7.3.

## Central translates

`centralShift κ θ` is the map `x ↦ ((θ x).1, (θ x).2 + κ)`, which translates the central
coordinate of `θ` by a fixed vector `κ`. `isAdmissibleEnlargedMap_centralShift` shows that a
central translate of an admissible map (KP Definition 14.0.1) is admissible. Points act on the
central factor by translation (`EnlargedCentral.smul_add`), so equivariance is preserved. For
the apartment clause, the same torus map works with the apartment map `a` replaced by its
central translate.

## The fixed point

`exists_admissible_conj_fixed` takes the following hypotheses for coefficient conjugation data
`Γ`, `Γ'` (`CoefficientConjugation`) on building data `B`, `B'` over `K` and a homomorphism
`f_K`:

- the conjugate `σ ⋆ θ` of every `f_K`-admissible map is admissible;
- the metric of `B̃'` is `dist(x, y) = √(d(x₁, y₁)² + ‖c(x₂) − c(y₂)‖²)` for a function `d` on the
  reduced building and an injective coordinate map `c` from the central factor to a Euclidean
  space `ℝⁿ`;
- the reduced action of `Γ'` preserves `d` and fixes a point `y₀`;
- the source action of `Γ` fixes a point `x₀ ∈ B̃`;
- a complete nonpositively curved metric space `E` with a bijection `e` onto the admissible
  maps, whose distance is the distance of the values at every source point;
- an admissible map `θ₀`.

The conclusion is an admissible map `θ` with `σ ⋆ θ = θ` for every `σ`.

The function `d` is only assumed to be real-valued, so its sign is not controlled. What the
proof uses is `|d|`: fixing the central coordinate gives
`dist((y, c), (z, c)) = √(d(y, z)²) = |d(y, z)|`. So `|d|` is the metric that `B̃'` induces on
the reduced coordinate along any slice `{(y, c)}` with `c` fixed. In particular `|d|` satisfies
the triangle inequality, and the reduced coefficient action preserves it.

The proof does not use an invariant metric on the central factor. It works on the subset `S ⊆ E`
of admissible maps `θ` with central coordinate `(θ x₀)₂ = 0`.

- `S` is closed, being the preimage of a point under the 1-Lipschitz map
  `θ ↦ c((θ x₀)₂)`, and is therefore complete.
- `S` is nonempty: it contains the central translate of `θ₀` by `−(θ₀ x₀)₂`.
- `Γ` acts on `S` by conjugation, since `(σ ⋆ θ)(x₀) = σ(θ x₀)` and the central action is linear,
  so it fixes the central coordinate `0`. The distance of `θ, ψ ∈ S` is the distance of their
  values at `x₀`, which is `|d|` of the reduced coordinates at `x₀`. The coefficient action sends
  `(y, 0)` to `(σ y, 0)` and preserves `d`, so it is isometric on `S`.
- `S` is nonpositively curved in the sense of `Metric.KP.IsNonpositivelyCurved`. For `θ, ψ ∈ S`
  take `μ ∈ E` satisfying the inequality of KP Definition 1.1.8 (`Metric.KP.IsNPCMidpoint`).
  Then `dist θ μ = dist ψ μ = D/2` with `D = dist θ ψ` (`IsNPCMidpoint.dist_left`,
  `IsNPCMidpoint.dist_right`). Write `P`, `Q`, `M` for the values of `θ`, `ψ`, `μ` at `x₀`, and
  `t` for the central distance `‖c(M₂) − c(0)‖`. Evaluating at `x₀` gives
  `D = |d(P₁, Q₁)|` and, with `a = |d(P₁, M₁)|` and `b = |d(Q₁, M₁)|`,
  `a² + t² = b² + t² = D²/4`. The triangle inequality for `|d|` gives `D ≤ a + b`, so
  `D² ≤ (a + b)² ≤ 2(a² + b²) = D² − 4t²`. Hence `t = 0`, so `μ ∈ S`. Since `S` carries the
  restricted metric, `μ` satisfies the same inequality in `S`.
- Orbits are bounded. Every conjugate of `θ ∈ S` stays within `2 · |d((θ x₀)₁, y₀)|` of `θ`,
  by the triangle inequality, the isometry of the action and `σ(y₀) = y₀`.

`Metric.KP.boundedActionFixedPoint` (KP Corollary 1.1.19) then gives a fixed point of the action
of `Aut(K/k)` on `S`.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Corollary 1.1.19, printed
p. 7; Definition 14.0.1, printed p. 490 (PDF p. 521); Proposition 14.7.1 and Corollary 14.7.2,
printed pp. 504–505 (PDF pp. 535–536).
