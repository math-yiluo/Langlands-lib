# Analyticity and determination of `K`-finite matrix coefficients

Module `Langlands.Representation.RealReductive.AnalyticMatrixCoefficientStatement`. It states
`Langlands.RealReductive.AnalyticMatrixCoefficientStatement` and does not prove it.

## Setting

`R : RealReductiveGroup 𝔸 G` is a linear real reductive group, `K = R.maximalCompact`,
`𝔤 = R.lieAlgebra`, `𝔤_ℂ = R.complexLieAlgebra = ℂ ⊗_ℝ 𝔤`, and `R.exp : 𝔤 → G` its exponential
map. `π` is a `FrechetRepresentation` of `G`, a jointly continuous representation on a
complete, Hausdorff, first countable, locally convex complex space `V`. Its Harish-Chandra
space `harishChandraSpace R π` is `V_K ∩ V^∞`, the smooth `K`-finite vectors, and
`IsHarishChandraModuleOf R π ρ dπ` says that `ρ(k)` is the restriction of `π(k)`, that
`dπ(1 ⊗ Y)` is the derivative `lieDerivativeFrechet R π Y` for `Y ∈ 𝔤`, and that `(ρ, dπ)` is a
`(𝔤_ℂ, K)`-module for `R.harishChandraPair` (module `HarishChandraModule`).

`IsEnvelopingCenterFinite R dπ v` (defined here) says that the vectors `dπ(z) v`, with `z` in
the centre `Z(𝔤_ℂ) = R.envelopingCenter` of the universal enveloping algebra acting through
`UniversalEnvelopingAlgebra.lift`, span a finite-dimensional subspace. Since `dπ(1 ⊗ Y)` is the
derivative along `Y`, `dπ(z)` is the action of `z` by iterated derivatives.

## The statement

For every such `R`, `π` and `(ρ, dπ)` with `IsHarishChandraModuleOf R π ρ dπ`:

- **(a) Analyticity.** For every `Z(𝔤_ℂ)`-finite `v` in the Harish-Chandra space, every
  continuous linear functional `ℓ` on `V`, every `x ∈ G`, every `d` and every real-linear map
  `L : ℝ^d → 𝔤`, the function `t ↦ ℓ(π(x · exp(L t)) v)` on `ℝ^d` is real analytic at `0`
  (Mathlib `AnalyticAt ℝ`).
- **(b) Determination.** Let `π'` be a second Fréchet representation, on `V'`; let `X` be a
  subspace of the Harish-Chandra space of `π` whose vectors are `Z(𝔤_ℂ)`-finite and which is
  stable under `ρ(k)`, `k ∈ K`, and under `dπ(1 ⊗ Y)`, `Y ∈ 𝔤`; and let `T` be a linear map from
  the Harish-Chandra space of `π` to that of `π'` with `T(ρ(k) w) = π'(k) T w` and
  `T(dπ(1 ⊗ Y) w) = dπ'(Y) T w` (the derivative `lieDerivativeFrechet R π' Y`) for `k ∈ K`,
  `Y ∈ 𝔤` and `w ∈ X`. If continuous linear functionals `ℓ` on `V` and `ℓ'` on `V'` satisfy
  `ℓ(π(k) w) = ℓ'(π'(k) T w)` for all `k ∈ K` and `w ∈ X`, then
  `ℓ(π(x) w) = ℓ'(π'(x) T w)` for all `x ∈ G` and `w ∈ X`.

In particular the coefficients `x ↦ ℓ(π(x) w)` of vectors `w` of an admissible
Harish-Chandra module are determined by the module and by the functionals `w ↦ ℓ(π(k) w)` on
it, whatever the completion.

## Choices of formulation

- Analyticity is stated in linear coordinates: for every real-linear `L : ℝ^d → 𝔤`. The norm
  of `𝔸` in the module `LieAlgebra` is a definition (`moduleNormedRing`), not an instance, so
  `R.lieAlgebra` has no normed-space instance; and a function on a finite-dimensional real space is analytic at a
  point exactly when its composites with linear maps from coordinate spaces are; taking `L` a
  linear isomorphism gives analyticity of `Y ↦ ℓ(π(x · exp Y) v)` at `0`, that is, of the
  coefficient at `x` in the exponential chart.
- In (b) `T` is defined on the whole Harish-Chandra space of `π` and intertwines only on `X`. A
  linear map on `X` extends linearly to the whole space, so this is no restriction. `T w` need
  not be assumed `Z(𝔤_ℂ)`-finite: the intertwining relations give
  `dπ'(Y₁) ⋯ dπ'(Yₙ) T w = T(dπ(1 ⊗ Y₁) ⋯ dπ(1 ⊗ Yₙ) w)` for `w ∈ X`.
- The `Z(𝔤_ℂ)`-action is read through a Harish-Chandra module `(ρ, dπ)` of `π`, given as a
  hypothesis; `dπ` is determined on the Harish-Chandra space by `dπ(1 ⊗ Y)` being the
  derivative.

## Mathematical content

Wallach 1988, 3.4.9, proves (a) for Hilbert representations and vectors `v ∈ H_K` on which the
Casimir operator `C` acts finitely. With `C_K` the Casimir operator of `𝔨` and `Δ = C − 2 C_K`,
the sum of the squares of an orthonormal basis of `𝔤` for `−B(·, θ ·)`, the vector `v` has
`p(Δ) v = 0` for a monic polynomial `p`, because `C` acts finitely and `C_K` acts on the
finite-dimensional span of `π(K) v`. A matrix coefficient `f` of `v` then satisfies
`p(Δ) f = 0` for the left-invariant operator `p(Δ)`, which is elliptic with analytic
coefficients in exponential coordinates, so `f` is real analytic (analytic elliptic regularity).
The argument uses only the function `f` and the equation `p(Δ) f = 0`. For a Fréchet
representation, a continuous functional `ℓ` and a smooth vector `v`, the function
`f(x) = ℓ(π(x) v)` is smooth with right derivatives `ℓ(π(x) dπ(D) v)`, `D ∈ U(𝔤)`, so the same
argument applies; `Z(𝔤_ℂ)`-finiteness contains the finiteness of `C`.

For (b), both sides are real analytic on `G` by (a) (for `T w` through the equation
`p(Δ) T w = T p(Δ) w = 0`). At `k ∈ K` their derivatives along `D ∈ U(𝔤)` are `ℓ(π(k) dπ(D) w)`
and `ℓ'(π'(k) dπ'(D) T w) = ℓ'(π'(k) T dπ(D) w)`, equal by hypothesis since `dπ(D) w ∈ X`. So the
two sides agree near `k`, hence on the component `k G⁰`, and `G = K G⁰`. This is the argument
of Wallach 1988, Theorem 3.4.11 (printed pp. 85–86), where an invertible `(𝔤, K)`-intertwiner of
Harish-Chandra modules of unitary representations is shown to intertwine `π(exp Y)` on `H_K` and
then the group actions through `G = K G⁰`.

The real reductive groups design note (`notes/representation/real-reductive-groups-design.md`,
item S2.10) records the statement, its proof outline and its consumers: the unitary
globalization statement (`UnitaryGlobalizationStatement`) and the matrix coefficients of the
archimedean blocks of `GL_n`.

## Sources

- N. R. Wallach, *Real Reductive Groups I*, Pure and Applied Mathematics 132, Academic Press,
  1988: 3.4.9, printed p. 85 (analytic vectors from the Casimir equation); Theorem 3.4.11 and
  its proof, printed pp. 85–86 (infinitesimal equivalence and `G = K G⁰`).
