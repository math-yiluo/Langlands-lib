# Proof of recovery of an admissible compact-finite module from its closure

`Langlands.Archimedean.compactFiniteClosureRecovery` proves
`CompactFiniteClosureRecoveryStatement` at independent universe levels `uK`, `uU` and
`uE`: for compact, second-countable topological groups `K` and `U` acting on a complex
Hilbert space `E` by commuting isometries with continuous orbits, and a complex
subspace `M` stable under both whose vectors are `K`-finite, have open stabilizers in
`U` and satisfy the finite-dimensionality of the `τ`-equivariant tuples of `U`-fixed
vectors, every `U`-fixed `K`-finite vector of the closure of `M` lies in `M`.

Both groups receive their Borel measurable structures, so the probability Haar
measures of the Library apply.

## The Lean proof

**Averaging over `U`.** `compactIsometricAverage` is the continuous linear operator
that averages `u ↦ ρ u x` against the probability Haar measure of `U`; its values are
`U`-fixed (`compactIsometricAverage_fixed`) and it fixes every `U`-fixed vector
(`compactIsometricAverage_eq_self`). For a vector `m` of `M` fixed by an open
subgroup `S`, the orbit map `u ↦ ρ u m` is locally constant, so its range is finite
(`IsLocallyConstant.range_finite`, `U` being compact). The span of this range is
finite-dimensional, hence closed, and lies in `M` by stability; the Bochner integral
of an integrable function with values in a closed convex set stays in it
(`Convex.integral_mem`), so the average of `m` lies in `M`. Let `N` be the subspace
of `U`-fixed vectors of `M`. The average maps `M` into `N`, and by continuity it maps
the closure of `M` into the closure of `N`. A `U`-fixed vector `x` of the closure of
`M` is its own average, so `x` lies in the closure of `N`.

**Recovery for `K`.** The subspace `N` is stable under `K` because the actions commute,
and its vectors are `K`-finite. Restricted to `N`, the action is an algebraic
representation `κ`. Its finiteness transfers along the inclusion of `N` into `E`
(a private lemma: finiteness of a vector is detected after an injective equivariant
linear map). The closure `C` of `N` is `K`-stable, and
`invariantSubmoduleRepresentation` restricts `π` to it; the inclusion of `N` into `C`
is injective, equivariant and has dense range.

`κ` is admissible in the sense of `IsAdmissibleGKModule`. For a continuous `τ`, take
the finite-dimensional subspace `A` of the hypothesis. A `K`-intertwiner `T` from `τ`
to `κ` (an element of `gkIntertwiners κ d τ`) gives the tuple of its values on the
standard basis vectors; the intertwining relation at a basis vector, expanded with
`LinearMap.pi_apply_eq_sum_univ`, is the tuple relation of the hypothesis, and the
entries of the tuple are `U`-fixed vectors of `M`, so the tuple lies in `A`. This
linear map from the intertwiners to `A` is injective, because a linear map on `ℂ^d`
is determined by its values on the standard basis (again
`LinearMap.pi_apply_eq_sum_univ`). Hence the space of intertwiners is finite
dimensional.

Isometry and continuity of the orbit maps give joint continuity of `π` on `K × E`
(a two-term estimate), so `IsContinuousRepresentation π` holds and passes to `C` by
`isContinuousRepresentation_invariantSubmodule`. Now
`compactHilbertAdmissibility`, applied to `κ`, the restricted action on `C` and the
inclusion, identifies the `K`-finite vectors of `C` with the image of `N`. The vector
`x` lies in `C` and is `K`-finite in `E`, hence in `C`; so it lies in `N`, and `N` is
contained in `M`.

## Correspondence with the source

The statement is internal; its provenance is explained on the page of
`CompactFiniteClosureRecoveryStatement`. The source followed is Jayce R. Getz and
Heekyoung Hahn, *An Introduction to Automorphic Representations, with a view toward
trace formulae*, Graduate Texts in Mathematics 300, Springer, 2024 (registered source
`getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`).

- **The two groups and the level.** In Getz–Hahn, §6.6, printed pp. 170–171 (PDF
  pp. 184–185), `K = K_∞ K^∞` with `K_∞` a maximal compact subgroup of `G(F_∞)` and
  `K^∞` a compact open subgroup of `G(𝔸_F^∞)`. In the Lean statement `K` plays the
  role of `K_∞` and `U` that of `K^∞`; the two actions commute as the actions of the
  archimedean and finite-adelic factors do. A smooth vector for the totally
  disconnected factor is fixed by an open subgroup, which is the open-stabilizer
  hypothesis on `M`.
- **Admissibility at a fixed level.** The setting of §6.6 is an irreducible unitary
  representation `(π, V)` of `G(𝔸_F)`. For an irreducible representation `σ` of a
  compact group, the `σ`-isotypic subspace is the sum of all subrepresentations
  equivalent to `σ`, as defined in the prose introducing (4.12), printed p. 114 (PDF
  p. 129). The proof of Theorem 6.6.2 shows, through the isomorphism (6.25),
  `V_fin(σ)^{K^∞} ≅ V_{∞,fin}(σ) ⊗ V^{∞ K^∞}`, that the `σ`-isotypic subspace of
  `N = V_fin^{K^∞}` is finite-dimensional for every `K_∞`-type `σ`. In the Lean
  statement a tuple `y` with `π k (y i) = ∑ j, τ k j i • y j` lists the values on the
  standard basis of a single `K`-intertwiner from `ℂ^d`, with `K` acting through
  `τ`, to the `U`-fixed vectors of `M`; it records the whole intertwiner, not one
  isotypic vector. In the setting of (6.25) the tuple hypothesis follows from that
  finiteness. Every intertwiner from an irreducible type `σ` takes values in the
  `σ`-isotypic subspace of `N`. A continuous finite-dimensional `τ` is completely
  reducible, `K` being compact, with finitely many irreducible constituents, so
  every column of an intertwiner from `τ` lies in the finite sum `W` of the
  isotypic subspaces of `N` for these constituents, and the Cartesian power of `W`
  indexed by `Fin d` serves as `A`. The Lean proof takes the tuple hypothesis as
  given and does not reprove (6.25).
- **Averaging.** Passing from `V` to `V^{K^∞}` is the projection onto `K^∞`-fixed
  vectors given by the Haar average over `K^∞`; the first part of the Lean proof
  shows that this projection maps `M` into its `U`-fixed vectors, so only the
  fixed-level admissibility is needed afterwards.
- **The closure step.** Theorems 4.4.9 and 4.4.10, printed p. 119 (PDF p. 134),
  compare an admissible (respectively unitary) Hilbert representation with its
  `(𝔤, K)`-module; Getz and Hahn quote them from Wallach, *Real Reductive Groups I*,
  Theorems 3.4.12 and 3.4.11, without proof. The second part of the Lean proof is the
  compact-group fact underlying such comparisons: the `K`-finite vectors of the
  closure of an admissible `K`-stable space of `K`-finite vectors are that space.
  The Library proves this fact as `compactHilbertAdmissibility`, with an averaging
  argument over `K` described on its page, not by Wallach's route.

The October 2026 errata of Getz and Hahn (registered source
`getz-hahn-2024-errata-2026-10`) correct the displayed isomorphism at the top of
printed p. 171, whose left side should read `(π, V_fin)`, and the reference to
"Lemma 4.4.9" in the proof of Theorem 6.6.2, which should be Theorem 4.4.9. Neither
correction concerns (6.25) or the finiteness used here.
