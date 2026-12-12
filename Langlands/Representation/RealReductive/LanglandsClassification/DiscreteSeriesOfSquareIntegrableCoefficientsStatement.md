# Discrete series from square-integrable coefficients

Lean module:
`Langlands.Representation.RealReductive.LanglandsClassification.DiscreteSeriesOfSquareIntegrableCoefficientsStatement`.

Declaration: `Langlands.RealReductive.DiscreteSeriesOfSquareIntegrableCoefficientsStatement R`,
a proposition about a linear real reductive group `R : RealReductiveGroup 𝔸 G`, with universe
parameters `u v w w' z` (the algebra `𝔸`, the group `G`, the carrier of the realization `σ`,
the carrier of the module `X`, the carrier of the given Hilbert representation `π`).

## Statement

Assume that `R` is of inner type (`R.IsInnerType`) and that `G` equals its subgroup
`⁰G = R.zeroGroup`. Let `μ` be a Haar measure on `⁰G` for its Borel σ-algebra. Let `X` be an
irreducible admissible `(𝔤_ℂ, K)`-module (`X.IsIrreducible`, `X.IsAdmissible`, with
`K = R.maximalCompact`). Let `π` be a Hilbert representation of `G` and let `(ρ, dπ)` be actions
of `K` and `𝔤_ℂ` on the space `harishChandraSpace R π.toFrechet` of smooth `K`-finite vectors
of `π` that agree with `π` on `K` and with the derivative of `π` on `𝔤`
(`IsHarishChandraModuleOf R π.toFrechet ρ dπ`). Suppose that

* `X` is isomorphic to this Harish-Chandra module of `π`
  (`X.IsEquivalent (GKModule.ofRepresentation π.toFrechet ρ dπ h)`), and
* for all smooth `K`-finite vectors `x, y` of `π`, the matrix coefficient
  `g ↦ ⟪x, π(g) y⟫` on `⁰G` is square integrable for `μ`.

Then there is a Hilbert representation `σ` of `G`, with carrier in the arbitrary universe `w`,
such that `σ` is an irreducible discrete series representation
(`R.IsIrreducibleDiscreteSeries σ`: topologically irreducible, admissible for `K`, unitary on
`⁰G`, with square-integrable `K`-finite matrix coefficients on `⁰G` for a Haar measure), and `X`
is isomorphic to the Harish-Chandra module of `σ`, formed with the standard actions
`harishChandraKAction` and `harishChandraLieAction` on the smooth `K`-finite vectors of `σ`.

The inner product `⟪·, ·⟫` is conjugate-linear in its first argument.

## Source

A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, 2nd ed., Mathematical Surveys and Monographs 67, AMS, 2000, Chapter IV,
Lemma 1.9, printed pp. 77–78: if `(π, H)` is an irreducible admissible representation of `G`
such that `g ↦ (π(g)v, w)` lies in `L²(⁰G)` for all `v, w ∈ H₀` (the `K`-finite vectors), then
there are an irreducible unitary representation `(σ, W)` of `⁰G` and `ν` such that `π` is
infinitesimally equivalent to `σ_ν` (1.8: `σ_ν(zg) = z^ν σ(g)` for `z` in the split component);
moreover `σ` can be taken inside the regular representation on `L²(⁰G)`.

The Lean statement is the case `⁰G = G` of this lemma, phrased for modules:

* With `G = ⁰G` the split component plays no role and `σ_ν` is `σ` itself, so the conclusion
  is a representation of `G`, unitary on `⁰G = G`. Infinitesimal equivalence is the isomorphism
  `X.IsEquivalent` of `(𝔤_ℂ, K)`-modules. Admissibility of `σ` and square integrability of its
  `K`-finite coefficients, part of `IsIrreducibleDiscreteSeries`, hold for the representation
  constructed in the source because it lies in `L²(⁰G)` and is irreducible and unitary.
* The hypothesis is placed on the `(𝔤_ℂ, K)`-module: the irreducible admissible module `X` is
  required to be isomorphic to the Harish-Chandra module of some Hilbert representation `π`,
  whose coefficients of smooth `K`-finite vectors are square integrable. In the source, `π` is
  irreducible and admissible, its `K`-finite vectors are smooth and form the irreducible
  admissible module `H₀`; this is the situation `X = H₀`. The proof in the source uses `π`
  only through `H₀` and its coefficients, which is why irreducibility and admissibility are
  asked of `X` rather than of `π`.
* The source works with groups for which `⁰G` is unimodular, so that `L²(⁰G)` carries left
  and right regular representations. Here this is ensured by `R.IsInnerType`, under which the
  Haar measures of `⁰G` are right invariant and invariant under inversion
  (`isMulRightInvariant_zeroGroup_haar`, `isInvInvariant_zeroGroup_haar`).
* Square integrability is asked for one Haar measure `μ`; Haar measures on `⁰G` are
  proportional, so this does not depend on the choice.
* The carrier universe of `σ` is arbitrary; that of `π` and that of `X` are independent of it.
