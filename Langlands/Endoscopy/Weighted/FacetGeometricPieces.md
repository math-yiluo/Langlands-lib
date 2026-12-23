# The pieces of the geometric cyclic grading

The module `Langlands.Endoscopy.Weighted.FacetGeometricPieces` breaks the
existence of a standard geometric cyclic grading
(`Facet.StandardGeometricGradingStatement` of
`Langlands.Endoscopy.Weighted.FacetTameDescentModel`) into five propositions
and an assembly statement. It defines the linear action of a tame operator on
the graded coordinates at a position and the realization of the transport data
by split coordinates over the residue field. It proves one identity
(`Facet.Transport.frobenius_eq_act`). It states the six propositions below and
proves none of them.

Throughout, `k` is the residue field, `k̄ = AlgebraicClosure k`, and
`Residues R k = ToralPoint D k̄ × (R → k̄)` are the graded coordinates: a
character coordinate and one coordinate for every root in `R`.

## Source

The route is the proof of Theorem 4.1.1 of J. Fintzen, *On the Moy–Prasad
filtration*, J. Eur. Math. Soc. 23 (2021), 4009–4063 (pp. 4048–4050). There
`𝒢` is the split reductive group with the root datum of `G`, and the action
`θ : μ_M → Aut 𝒢` is the product of two actions. One is the action `ϑ` of a
generator of the tame inertia on the root datum, made into automorphisms of
`𝒢` by a Chevalley system. The other is `Ad(λ(·))` for a cocharacter `λ` with
`x = x₀ + λ/M`. The fixed-point locus is smooth and closed, with reductive
neutral component on geometric fibres (the results cited there as
[5, Propositions A.8.10 and A.8.12]). The Moy–Prasad quotient of depth
`d/M` is a weight space of `ϑ · Ad(λ(ζ_M))` for a primitive `M`-th root of
unity `ζ_M`: the comparison with the quotient is made through an automorphism
of `𝒢` that preserves the torus and rescales the root vectors `x_α` by constants
`C_α` (pp. 4049–4050).

In this module the comparison is made over `k̄`, one tame operator at a time:
the split chart realizes each tame operator by an automorphism `lift ϑ ∘ Ad g`
of this shape, and the graded Lie identification is the eigenspace
decomposition of the automorphism realizing a generator of the inertia
action.

## Definitions

* `Facet.Transport.act t v τ z` is the `k̄`-linear action of the tame operator
  `τ` on `z ∈ Residues R k` at the position `v`. The character coordinate
  becomes `z.1 ∘ (t.weight τ)⁻¹`. The root coordinate becomes
  `b ↦ t.residue τ a · τ.multiplier (−v(a)) · z.2 a` with
  `a = (t.index τ)⁻¹ b`. For an operator with trivial Galois part,
  `Transport.geometricGrade t v d` consists of the coordinates with
  `z = τ.multiplier d • t.act v τ z` under the vanishing conditions of that
  grade, where
  `τ.multiplier (d − v(a)) = τ.multiplier d · τ.multiplier (−v(a))` is used
  at depths with denominators prime to the residue characteristic. So on the
  inertia-fixed grade of depth `d`, `t.act v τ` acts by
  `(τ.multiplier d)⁻¹`. This explanation is not a theorem of the module.
* `Facet.Transport.frobenius_eq_act` (proved): for a tame operator with
  trivial inertia part, the semilinear action `t.frobenius τ` is `t.act v τ`
  applied after the Galois part `τ.gamma` acts coordinatewise. The proof
  compares the root coordinates and uses
  `TameOperator.multiplier_eq_one_of_zeta`.
* `Facet.SplitChart.Realizes S t v`: for every tame operator `τ` there are a
  based root-datum automorphism `ϑ` of finite order of the pinning of `S` and
  a geometric point `g` of `S.G` with two properties, where
  `φ = basedRootDatumAutLift ϑ ∘ Ad g`. First, `φ` carries every torus point
  `h` to a torus point `h'` with `χ(h) = (t.weight τ χ)(h')` for every
  character `χ`. Second, `Lie(φ)` sends `S.expand z` to
  `S.expand (t.act v τ z)` for every `z`.

## The five pieces

* `Facet.SplitModelStatement`: a chart over the local field normalized by the
  words `w` gives a split chart `S` over `k` normalized by the same words,
  rational over `k` (`SplitChart.Rational`), whose base change to `k̄` has
  split rank at most the rank of the character lattice. This is the split
  group `𝒢` of the source over the residue field, with the root vectors
  produced from a pinning by the words.
* `Facet.SplitRealizationStatement` (the integral comparison): under the
  hypotheses of the grading statement (`WaldspurgerGood N p`,
  `rank D.X ≤ N`, a chart normalized by `w` realizing `t`, a position `v` of
  `t`, root values with denominators prime to `p`), every rational split chart
  normalized by `w` realizes `t` at `v`. The quantifier over all such split
  charts is expected to hold because the words fix the signs of the root
  vectors, as in the Tits group. The comparison constants `C_α` of the source
  are then given by the residues and multipliers of `t`.
* `Facet.TransportGenerationStatement` (tame generation): when a chart
  realizes `t` at such a position, there are inertia operators `τ₀`, `τ₁`
  (trivial Galois part), an integer `m > 0` invertible in `k` and a primitive
  `m`-th root of unity `ζ` with the following properties.
  - `τ₀.multiplier s = ζ ^ n` whenever `s · m = n`.
  - `(t.act v τ₀)^[m] = id` and `t.weight τ₀ ^ m = 1`.
  - Every inertia operator acts as a power `c` of `τ₀`, with multipliers the
    `c`-th powers on `m⁻¹ℤ`.
  - `τ₁` acts trivially, and its multiplier equals `1` at a depth with
    denominator prime to `p` only if that depth lies in `m⁻¹ℤ`.
  - The Frobenius operator conjugates the action of `τ₀` to its `q`-th power,
    `q = |k|`, on coordinates and on characters.

  This is the tame inertia `μ_M` of the source with `M = m` and its relation
  `Frob ∘ σ ∘ Frob⁻¹ = σ^q` to the Frobenius.
* `Facet.SplitRigidityStatement`: an automorphism of the geometric group of a
  split chart fixing every torus point and every vector `S.expand z` is the
  identity.
* `Facet.RootsGradeStatement`: for an automorphism `α` with `α ^ m = 1` of an
  affine group over a field `K` and a primitive `m`-th root of unity `ζ` in `K`,
  the grade `n` of the action of `μ_m` through `α`
  (`FiniteOrderAction.rootsAction`) is the eigenspace of the differential of
  `α` for the eigenvalue `ζ ^ n`.

## The assembly

`Facet.GeometricAssemblyStatement` states that the five pieces imply
`Facet.StandardGeometricGradingStatement`. The intended construction is as
follows. Take `S` from the split model, the realization `φ₀` of `τ₀` given by
the integral comparison, and `θ = φ₀`, with the root of unity of the grading
equal to `ζ⁻¹`. Then the grade `n = d · m` is the eigenspace of `Lie(φ₀)` for
the eigenvalue `(τ₀.multiplier d)⁻¹ = ζ^{−n}`, and this eigenspace is the
inertia-fixed grade of depth `d`. The torus clause of the realization is the
condition `GeometricGrading.InertiaTorus` with `τ = τ₀`. Rigidity gives
`θ ^ m = 1` and the relation between `θ` and the Frobenius twist, which
realizes `frobeniusOperator k`. The fixed group and its closed inclusion come
from the representability of fixed subgroups of finite-order automorphisms.
In Fintzen's indexing the piece of depth `d/M` is `Lie(𝒢)_{M−d}` for
`ϑ · Ad(λ(ζ_M))`. Here the generator is realized by `φ₀` and the eigenvalue is
inverted, which turns `M − d` into `d · m`.
