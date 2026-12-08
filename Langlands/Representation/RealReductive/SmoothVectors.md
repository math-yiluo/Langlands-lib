# Lie derivatives and smooth vectors of Fréchet representations

This module defines, in the namespace `Langlands.RealReductive`, the
derivative of a Fréchet representation of a linear real reductive group
along an element of its Lie algebra, the iterated derivatives along words,
the space of smooth vectors, continuity of a linear form on the smooth
vectors, and the passage from a Hilbert representation to a Fréchet
representation on the same space. It proves the elementary facts listed
below and nothing more; in particular it does not compare its definitions
with the normed-carrier definitions of
[`Langlands.Representation.Archimedean.SmoothVectors`](../Archimedean/SmoothVectors.md).

## Setting

Throughout, `R : RealReductiveGroup 𝔸 G` is a linear real reductive group
in the finite-dimensional real algebra `𝔸`, with Lie algebra
`R.lieAlgebra` and exponential map `R.exp : R.lieAlgebra → G` (module
[`LieAlgebra`](LieAlgebra.md)), and `π : FrechetRepresentation G` is a
jointly continuous representation on a Hausdorff, complete, first countable,
locally convex complex space `π.Space` (module
[`Representation`](Representation.md)). A real number acts on `π.Space` by
restriction of scalars: `t • x` is `(t : ℂ) • x`.

The normed-carrier notions `Langlands.Archimedean.smoothVectors`,
`lieDerivative`, `iteratedLieDerivative` and `IsContinuousOnSmoothVectors`
are defined through Mathlib's `ContMDiff` and `mfderiv`, which need a normed
target. A Fréchet space such as `ℂ^ℕ` with the product topology has no
compatible norm, so the definitions here use only the topology and the
module structure of the carrier; the normed-carrier definitions are left
unchanged.

## Definitions

- `HasLieDerivativeFrechet R π X v w`, for `X : R.lieAlgebra` and
  `v w : π.Space`: the difference quotients
  `t⁻¹ • (π.action (R.exp (t • X)) v - v)` tend to `w` as `t → 0` in the
  punctured neighbourhood filter `𝓝[≠] (0 : ℝ)`. This is the limit (3.8b)
  of Knapp, by which `dπ(X)v` is computed for a `C^∞` vector. The value
  `t = 0` is excluded because the quotient is not defined there.
- `lieDerivativeFrechet R π X v`, the derivative `dπ(X)v`: the limit
  `limUnder (𝓝[≠] 0)` of the same quotients. When the quotients have no
  limit, `limUnder` returns an unspecified vector; the definition is meant
  to be used only where `HasLieDerivativeFrechet R π X v w` holds for some
  `w`, and then it equals `w`.
- `iteratedLieDerivativeFrechet R π Xs v`: for the word
  `Xs = [X₁, …, X_k]` it is `dπ(X₁)(dπ(X₂)(⋯ dπ(X_k) v))`, and for the
  empty word it is `v`. The order is that of
  `Langlands.Archimedean.iteratedLieDerivative`: the last letter acts
  first.
- `smoothVectorsFrechet R π : Submodule ℂ π.Space`, the smooth vectors
  `V^∞`: the vectors `v` such that for every word `Xs`
  - for every `X`, `HasLieDerivativeFrechet R π X (dπ(Xs)v) (dπ(X :: Xs)v)`
    holds, so the derivative along `X` of `dπ(Xs)v` exists, and
  - the orbit map `g ↦ π.action g (dπ(Xs)v)` is continuous.

  By induction on the length of a word, every iterated derivative of a
  smooth vector exists as a limit of difference quotients. For a
  `FrechetRepresentation` the action is jointly continuous, so every orbit
  map is continuous (compose `π.continuous_action` with `g ↦ (g, x)`; the
  module does not state this as a lemma) and the second clause holds for
  every vector. It records the continuity of the orbit maps of the
  iterated derivatives,
  which together with the derivatives at the identity gives the
  derivatives of the orbit map along left-invariant vector fields:
  `π(g exp(tX))u - π(g)u = π(g)(π(exp tX)u - u)`, so the derivative at `g`
  along `X` of the orbit map of `u` is `π(g)(dπ(X)u)`. The module does not
  prove that this space equals the space of vectors with `C^∞` orbit maps
  used by Borel–Wallach and Knapp.
- `IsContinuousOnSmoothVectorsFrechet R π ℓ`, for a complex-linear form
  `ℓ` on `smoothVectorsFrechet R π`: there are a continuous seminorm
  `p : Seminorm ℂ π.Space`, a finite set `S` of words and a real constant
  `C` such that `‖ℓ v‖ ≤ C * ∑ Xs ∈ S, p (dπ(Xs)v)` for every smooth `v`.
  This is continuity for the locally convex topology on `V^∞` defined by
  the seminorms `v ↦ p(dπ(X₁ ⋯ X_k)v)`, `p` a continuous seminorm of the
  carrier: a linear form is continuous for the topology of a family of
  seminorms exactly when it is bounded by a constant times finitely many of
  them, and a finite sum of continuous seminorms is again a continuous
  seminorm, so one seminorm `p` suffices. It has the form of
  `Langlands.Archimedean.IsContinuousOnSmoothVectors`, with `p` in place of
  the norm.
- `HilbertRepresentation.toFrechet : HilbertRepresentation G →
  FrechetRepresentation G`: the same space, with the uniformity of its
  norm, and the same action. A Hilbert space is complete, Hausdorff, first
  countable and locally convex (`NormedSpace.toLocallyConvexSpace`), and the
  joint continuity `Langlands.Archimedean.IsContinuousRepresentation` of the
  Hilbert action is the same formula as `IsJointlyContinuous`. The space,
  the action, the uniformity, the topology and both scalar actions of
  `π.toFrechet` are those of `π` by definition.

## Results

- `iteratedLieDerivativeFrechet_nil` (`dπ([])v = v`) and
  `iteratedLieDerivativeFrechet_cons`
  (`dπ(X :: Xs)v = dπ(X)(dπ(Xs)v)`), both by definition and tagged
  `@[simp]`.
- `HasLieDerivativeFrechet.lieDerivativeFrechet_eq`: if
  `HasLieDerivativeFrechet R π X v w` then `lieDerivativeFrechet R π X v = w`.
  Limits in the Hausdorff space `π.Space` along the proper filter
  `𝓝[≠] (0 : ℝ)` are unique (Mathlib's `Filter.Tendsto.limUnder_eq`).
- `mem_smoothVectorsFrechet_iff`: membership in `smoothVectorsFrechet R π`
  is the condition above, by definition.
- The submodule structure of `smoothVectorsFrechet R π` is proved in the
  definition. The difference quotients of `0` vanish, those of `a + b` are
  the sums of those of `a` and `b`, and those of `c • a` are `c` times those
  of `a` (the real scalar `t⁻¹` acts as the complex number `t⁻¹`, which
  commutes with `c`). Hence the derivative relation is preserved by these
  operations, and by induction on the word and uniqueness of limits the
  iterated derivatives of `0`, `v + w` and `c • v` are `0`, the sums, and
  `c` times those of `v`. The orbit maps of these iterated derivatives are
  `0`, sums and scalar multiples of continuous maps, since every
  `π.action g` is complex-linear.

## Source

- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
  Representations of Reductive Groups*, 2nd ed. (2000), 0.2.3, printed p. 3
  (PDF p. 22): differentiable vectors `V^∞` (vectors with `C^∞` orbit maps),
  the representation of `𝔤` on them, the `C^∞` topology induced from
  `C^∞(G; V)`, and, for a Hilbert space `V`, the description of that
  topology by the seminorms `v ↦ ‖Xv‖` with `X` in the enveloping algebra.
  Source ID `borel-wallach-2000-continuous-cohomology-2nd-ed`, PDF SHA-256
  `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview
  Based on Examples* (1986), §III.3, printed pp. 51–52 (PDF pp. 65–66):
  `C^∞` vectors of a representation on a Hilbert space and the derived
  action `φ(X)v`, which by (3.8b) is the limit of
  `(Φ(exp tX)v − v)/t` as `t → 0`. Source ID
  `knapp-1986-representation-theory-semisimple-groups`, PDF SHA-256
  `a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.

The sources state these notions for `C^∞` vectors; the module takes the
limits (3.8b) at the identity, iterated along words, as its definition, as
described in §2.1 of the design note
[`notes/representation/real-reductive-groups-design.md`](../../../notes/representation/real-reductive-groups-design.md).
