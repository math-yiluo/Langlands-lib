# Jacquet integrals stabilized relative to the Levi unipotent group

This module restates Shahidi's two Jacquet integrals with a stabilization notion that
admits only the truncations stable under the upper unipotent group of the Levi subgroup
normalizing the integrated radical. The integrands are the published
`jacquetIntegrand m n ψ ℓ f` and `swappedJacquetIntegrand m n ψ ℓ f` of
`Langlands.Representation.Shahidi.JacquetIntegral`, unchanged. Only the stabilization
changes: `HasActionStableIntegral` of `Langlands.HarmonicAnalysis.ActionStableIntegral`
replaces `HasStableIntegral`.

All declarations are in `Langlands.Shahidi`. `F` is a field with a topology, `ψ` a unitary
additive character of `F`, `ℓ : V → ℂ` a linear functional, and `N_k(F)` the upper
unipotent group `Langlands.GeneralLinear.upperUnipotent k F` of `GL_k(F)`.

## The action

`leviUnipotentAction` lets `N_r(R) × N_c(R)` act on `r × c` matrices over a commutative
ring `R` by

  `(u₁, u₂) • a = u₁ a u₂⁻¹`

(`leviUnipotent_smul_def`). This is a distributive action: each element acts additively.
Each element acts continuously when `R` is a topological ring (a `ContinuousConstSMul`
instance).

**The sides and the block order.** The module checks them in Lean against the Library's
coordinates of the two radicals:

- `upper_leviSmul`: for `u ∈ N_r × N_c`,
  `upper r c (u • a) = d · upper r c a · d⁻¹` with `d = blockSum(u₁, u₂) = diag(u₁, u₂)`.
  Here `upper r c a = [[1_r, a], [0, 1_c]]`, the radical of the parabolic of type
  `(r, c)`, normalized by the Levi subgroup `GL_r × GL_c`. The proof multiplies the block
  matrices: `[[1, u₁ a u₂⁻¹], [0, 1]] · diag(u₁, u₂) = diag(u₁, u₂) · [[1, a], [0, 1]]`.
- `intertwiningUnipotent_leviSmul`: for `u ∈ N_c × N_r` and an `c × r` matrix `a`,
  `intertwiningUnipotent r c (u • a) = d' · intertwiningUnipotent r c a · d'⁻¹` with
  `d' = swapRank r c (diag(u₁, u₂))`. The Library defines
  `intertwiningUnipotent r c a = swapRank r c (upper c r a)`, the exchanged radical `U'` of
  Shahidi's intertwining integral inside `GL_(r+c)`, whose blocks are of sizes `(c, r)`; it
  is normalized by the transported Levi subgroup `GL_c × GL_r`. The theorem follows from
  `upper_leviSmul` because `swapRank r c` is a group isomorphism.

For the Jacquet integral (0.2) the integration variable is the exchanged radical
`U' = {intertwiningUnipotent (m+1) (n+1) a}` with `a` an `(n+1) × (m+1)` matrix; so the
acting group is `N_(n+1)(F) × N_(m+1)(F)`, the upper unipotent group of the Levi
subgroup `GL_(n+1) × GL_(m+1)` normalizing `U'`. For the swapped integral the variable is
the radical `{upper (m+1) (n+1) a}` with `a` an `(m+1) × (n+1)` matrix, and the acting
group is `N_(m+1)(F) × N_(n+1)(F)`.

**The kernels are invariant.** `leviUnipotent_smul_last_zero` proves that the corner entry
`a_(last, 0)` (last row, first column) of an `(r+1) × (c+1)` matrix is unchanged by the
action: `(u₁ a u₂⁻¹)_(last, 0) = a_(last, 0)`, because the last row of `u₁` and the first
column of `u₂⁻¹` are those of the identity. The Library's kernels depend only on that entry:
`intertwiningJacquetKernel m n ψ a = ψ(−a_(n, 0))` (`intertwiningJacquetKernel_eq_neg_corner`)
and `upperJacquetKernel m n ψ a = ψ(−a_(m, 0))` (`upperJacquetKernel_eq_neg_corner`, proved
here from `upperJacquetKernel_eq_inv` and the superdiagonal sum of the two-block upper
character). Hence `intertwiningJacquetKernel_leviSmul` and `upperJacquetKernel_leviSmul`:
both kernels are invariant under the respective action.

**The Haar measure is invariant.** For fixed `(u₁, u₂)` the map `a ↦ u₁ a u₂⁻¹` is
`F`-linear on `F^(r × c)` with determinant `det(u₁)^c · det(u₂)^(−r) = 1`, and a linear
automorphism multiplies an additive Haar measure by the absolute value of its
determinant. So every additive Haar measure on the matrices, in particular the product
measures `rectangularMeasure ν r c`, is invariant. This module states the predicates for
an arbitrary measure `μ` and records the invariance in this paragraph only; no Lean
statement uses it.

**Rank one.** `subsingleton_upperUnipotent_one`: `N_1(R)` is trivial, since its only entry
is the diagonal entry `1`.

## Definitions

With `X = Matrix (Fin (n+1)) (Fin (m+1)) F` and the integrand `jacquetIntegrand`:

- `HasLeviJacquetIntegral m n ψ ℓ μ f z` is
  `HasActionStableIntegral (N_(n+1)(F) × N_(m+1)(F)) μ (jacquetIntegrand m n ψ ℓ f) z`.
  So there are a compact open subgroup `Γ₀ ⊆ N_(n+1)(F) × N_(m+1)(F)` and a compact open
  additive subgroup `K₀ ⊆ X` such that for every compact open additive subgroup `L ⊇ K₀`
  with `u₁ L u₂⁻¹ ⊆ L` for all `(u₁, u₂) ∈ Γ₀`, the function
  `a ↦ ψ(−a_(n,0)) ℓ(f(w_(m,n) · intertwiningUnipotent a))` is integrable on `L` with
  integral `z`. Here `w_(m,n) = blockWeyl (m+1) (n+1) F`.
- `HasLeviSwappedJacquetIntegral m n ψ ℓ μ f z` is
  `HasActionStableIntegral (N_(m+1)(F) × N_(n+1)(F)) μ (swappedJacquetIntegrand m n ψ ℓ f) z`
  on `Matrix (Fin (m+1)) (Fin (n+1)) F`, with integrand
  `a ↦ ψ(−a_(m,0)) ℓ(f(w_(m,n)⁻¹ · upper a))`.

## Ranks (1, 1)

`hasLeviJacquetIntegral_zero_zero_iff` and `hasLeviSwappedJacquetIntegral_zero_zero_iff`:
at `m = n = 0` the acting group `N_1 × N_1` is trivial, so by
`hasActionStableIntegral_iff_of_subsingleton` the new predicates are equivalent to the
published `HasJacquetIntegral 0 0` and `HasSwappedJacquetIntegral 0 0`.

## Why the published stabilization is replaced

Shahidi (1984) prints the stabilization remark in §1, "The case `GL_n × GL_n`", whose
standing hypotheses (printed page 73) are equal ranks `m = n`, the Weyl element
`w₀ = w_(n,n)`, `π₁` and `π₂` unitary and `π₂` supercuspidal. After (1.1), printed page
78: every `f ∈ I(s, π)` is `f₁ + f₂`, with `f₁` of compact support modulo `P` in `PV` and
`∫_(V₀) ⟨f₂(v), λ₁ ⊗ λ₂⟩ χ'(v)‾ dv = 0`, "where `V₀` is any compact open subgroup of `V`
which is larger than a fixed one depending only on `f`"; so the integral (1.1) "may be
considered to be only over a sufficiently large open compact subgroup of `V`". The
Library's `HasJacquetIntegral` applies this reading to the general Jacquet integral (0.2)
of printed page 72 at all ranks `(m + 1, n + 1)` and for all generic pairs, as
`HasStableIntegral`: every compact open additive subgroup containing a fixed one gives the
same value. The following computation is a counterexample to that all-ranks predicate at
the unequal ranks `(2, 1)`, where the equal-rank remark of page 78 does not apply; it says
nothing about the setting of §1.

**The ranks (2, 1) computation** (`m = 1`, `n = 0`, so `G = GL_3`, `P` of type `(2, 1)`).

- *Field and character.* `F = ℚ₃(i)`, `𝒪 = ℤ₃[i]`, and `ψ = ψ₃ ∘ Tr` with `ψ₃` of
  conductor `ℤ₃`. Then `ψ` is trivial on `𝒪` and not on `3⁻¹𝒪`, and trivial on the line
  `ℚ₃ i` (whose elements have trace zero).
- *The section.* Take any generic pair `π₁` of `GL_2(F)` and `π₂` of `GL_1(F)`, any
  parameter `s`, and nonzero Whittaker functionals `ℓ₁`, `ℓ₂`. Let `C₀` be the permutation
  matrix with rows `e₂, e₃, e₁`, and choose a smooth section `h` with
  `h(C₀⁻¹) = v₁ ⊗ v₂`, `ℓ₁(v₁) ≠ 0`, `ℓ₂(v₂) ≠ 0`.
- *The integrand.* The general integral (0.2) of printed page 72 integrates over
  `w_(m,n) · U'`, with `U'` the exchanged radical. For the right translate
  `f(g) = h(g w_(m,n)⁻¹)` the integrand becomes a function of
  `w_(m,n) · intertwiningUnipotent a · w_(m,n)⁻¹ = lower (m+1) (n+1) F a`, the
  block-Weyl conjugate of `U'`, which at ranks `(2, 1)` is the lower radical of `GL_3`:
  the lower unipotent matrix `g(u, v)`
  with last row `(u, v, 1)`, where `(u, v) = a ∈ F^(1 × 2)`. So the integrand of `f` is
  `I(u, v) = ψ(−u) (ℓ₁ ⊗ ℓ₂)(h(g(u, v)))` (`jacquetIntegrand_rightTranslate_inv` and
  `intertwiningJacquetKernel_eq_neg_corner`).
- *Two truncations.* Let `L = 3^(−R) 𝒪²` with `R` large, `x = 3^(−d) i` with `d > 2R`,
  `K = L + ℤ₃ (x, x²)` and `K' = L + 3ℤ₃ (x, x²)`. Both are compact open additive
  subgroups containing `L`.
- *The difference.* `K \ K'` is the union of the `L`-cosets of `(kx, kx²)`, `k ∈ ℤ₃ˣ`.
  Writing `g(u, v) = p · C₀⁻¹ · z` with `p ∈ P` and `z` near the identity shows that at
  `(kx + a, kx² + b)`, `(a, b) ∈ L`, the integrand is `D(k) ψ((1/k − 1) a)`: the kernel
  contributes `ψ(−kx − a) = ψ(−a)`, the Whittaker functional of `π₁` contributes
  `ψ(−v/u) = ψ(−x) ψ(a/k) = ψ(a/k)` up to terms in `𝒪` (this uses `d > 2R`), and the rest
  is a locally constant `D(k)` with `D(k) = D(1)` for `k ∈ 1 + 3^R ℤ₃` once `R` is large.
  At `k = 1` the torus part of `p` is central, so `D(1)` is a nonzero multiple of
  `ℓ₁(v₁) ℓ₂(v₂)`. Integrating the character `a ↦ ψ((1/k − 1) a)` over `3^(−R)𝒪` gives
  zero unless `k ∈ 1 + 3^R ℤ₃`; each surviving coset contributes `D(1) μ(L)`. Hence
  `∫_K I − ∫_(K') I = N D(1) μ(L) ≠ 0` for a positive integer `N`.

Given any compact open additive threshold `K₀`, take `R` so large that `K₀ ⊆ L`; then `K`
and `K'` both contain `K₀` and give different truncated integrals. So no threshold makes
the truncated integrals of `I` constant over all compact open additive subgroups
containing it, and `I` is the integrand of a smooth section of `I(s, π₁ ⊗ π₂)`.

**What lies behind it.** The functional `h ↦ (ℓ₁ ⊗ ℓ₂)(h(C₀⁻¹))` is equivariant under the
radical with the Jacquet character and vanishes on the sections supported in the open
cell, but it is not equivariant under the unipotent group of the Levi subgroup. The
published predicate requires every sufficiently large compact open additive subgroup to
give the value, so it forces pairs such as `K` and `K'` to be tested, and their
difference detects this functional. Cofinality is not what separates the two notions: for
a fixed compact open subgroup `Γ₀` of the Levi unipotent group the `Γ₀`-stable compact
open additive subgroups are still cofinal (every compact open additive subgroup lies in
one, by the argument of the section on the uniqueness hypothesis). What separates them is that `K` and `K'` are not stable
under `Γ₀` once `R` is large (the exclusion check below), while on `Γ₀`-stable
truncations the classical argument below gives a stable value.

**Why not `𝒪`-lattices.** The two truncations `K` and `K'` are `ℤ₃`-modules and not
`𝒪`-modules, so requiring `L` to be an `𝒪`-lattice would exclude them. But no proof is
known that all `𝒪`-lattices beyond a threshold give the same value: the classical argument
below needs the truncation to be stable under the Levi unipotent group, and `𝒪`-lattices
need not be (for instance `3^(−R')𝒪 × 3^(−R)𝒪` with `R' − R` large is not stable under the
shears of a fixed compact open subgroup).

## The exclusion check

At ranks `(2, 1)` the acting group is `N_1 × N_2`, and `(1, [[1, t], [0, 1]])` acts on rows
by `(u, v) ↦ (u, v − t u)`: a shear. For `t ∈ ℚ₃`:

- the shear maps `L + ℤ₃ (x, x²)` into itself only when `t ∈ 3^(d−R) ℤ₃`: the image of
  `(x, x²)` differs from it by `(0, −t x)`, and writing `(0, −t x) = (a + kx, b + kx²)`
  with `(a, b) ∈ L`, `k ∈ ℤ₃`, the imaginary part of the second coordinate gives
  `t 3^(−d) ∈ 3^(−R) ℤ₃`;
- it maps `L + 3ℤ₃ (x, x²)` into itself only when `t ∈ 3^(d−1−R) ℤ₃`.

The quantifiers come in this order. `HasLeviJacquetIntegral` first fixes its threshold: a
compact open subgroup `Γ₀` of `N_1 × N_2 ≅ F` and a compact open additive subgroup `K₀`.
This `Γ₀` contains `3^c ℤ₃` for some `c`. Only then is `R` taken large: for every
`R > c` with `K₀ ⊆ L`, and `d > 2R` as in the computation (so that `d − 1 − R ≥ R > c`),
the shears by `t ∈ 3^c ℤ₃ \ 3^R ℤ₃` lie in `Γ₀` and preserve neither truncation, so
neither `K` nor `K'` is stable under `Γ₀`. Hence, whatever threshold `(Γ₀, K₀)` is
fixed, the truncations of the computation built with `R` large relative to it are not
admitted by `HasLeviJacquetIntegral`. At ranks `(1, 1)` the acting group is trivial, and
the corrected notion is the published one.

## The classical argument for stabilization

The following argument, from Casselman–Shalika and Rodier, shows that the corrected
Jacquet integrals stabilize for every smooth section of the two-block induced
representations of generic pairs. This module does not formalize it.

Let `U` be the maximal upper unipotent subgroup of `GL_(m+n+2)(F)`, `ψ_U` the generic
character whose conjugate is the Jacquet kernel, and `N_M'` the upper unipotent group of
the Levi subgroup normalizing `U'`, so that `U = N_M' ⋉ U'`.

1. *`Γ₀ ⋉ L` is a compact open subgroup of `U`.* If `Γ₀ ⊆ N_M'` is a compact open
   subgroup and `L ⊆ U'` (in coordinates) is a compact open additive subgroup stable under
   `Γ₀`, then `Γ₀ L = {γ · u'(a) : γ ∈ Γ₀, a ∈ L}` is a subgroup of `U`, because
   `γ u'(a) γ⁻¹ = u'(γ • a)` (`intertwiningUnipotent_leviSmul`), and it is compact and
   open.
2. *Left invariance.* The function `Φ_f(u) = (ℓ₁ ⊗ ℓ₂)(f(w u)) ψ_U(u)⁻¹` on `U` is left
   invariant under `N_M'`: for `γ ∈ N_M'`, `wγw⁻¹` lies in the upper unipotent group
   `N_(m+1) × N_(n+1)` of the Levi subgroup `GL_(m+1) × GL_(n+1)` of the inducing
   parabolic, on which `f` transforms by `π₁ ⊗ π₂` (the modulus character is trivial
   there) and `ℓ₁ ⊗ ℓ₂` by the restriction of the generic character, which is
   `ψ_U(γ)`. The Haar measure of `U'` is invariant under `N_M'` (see above), so the Haar
   measure of `U = N_M' ⋉ U'` is the product of those of the factors. Hence, with the
   Haar measure of `U` on `Γ₀ L` written as `dγ da`,
   `∫_(Γ₀ L) Φ_f = vol(Γ₀) ∫_L Φ_f(u'(a)) da`, and `Φ_f(u'(a))` is the integrand
   `jacquetIntegrand m n ψ ℓ f a`.
3. *Decomposition of sections.* Every smooth section is
   `f = f₀ + Σᵢ (ρ(uᵢ) − ψ_U(uᵢ)) gᵢ` with `f₀` supported in the open cell and `uᵢ ∈ U`.
   The reason: the sections supported in the open cell form a subrepresentation of `U`,
   the quotient by it is the space of restrictions to the closed complement of the open
   cell, and the twisted Jacquet module of that quotient for `(U, ψ_U)` is zero
   (Casselman–Shalika 1980, §2, proof of Lemma 2.2, Step (1), for principal series;
   Rodier, Chapter V.2, Théorème 4 and its proof, for parabolic induction). By exactness
   of the twisted Jacquet functor, `f − f₀` lies in the span of the vectors
   `ρ(u)g − ψ_U(u)g`.
4. *Integration kills the sum.* For `u₀ ∈ U`,
   `Φ_(ρ(u₀)g − ψ_U(u₀)g)(u) = ψ_U(u₀)(Φ_g(u u₀) − Φ_g(u))`, whose integral over any compact
   open subgroup of `U` containing `u₀` vanishes. Choose `Γ₀` containing the `N_M'`-parts of
   the `uᵢ` and `K₀` containing their `U'`-parts and the support of `a ↦ Φ_(f₀)(u'(a))`
   (compact, since `f₀` has compact support modulo `P` in the open cell). For every
   compact open `L ⊇ K₀` stable under `Γ₀`, steps 1, 2 and the vanishing give
   `∫_L jacquetIntegrand f = ∫_L jacquetIntegrand f₀`, the full integral of the compactly
   supported `f₀`-integrand. So `f` has a Levi-stabilized Jacquet integral.

The same argument applies to the swapped integral with the roles of the blocks exchanged.

## The uniqueness hypothesis holds for the Jacquet action

`HasCommonAdmissibleTruncations` holds for `N_(n+1)(F) × N_(m+1)(F)` acting on
`(n+1) × (m+1)` matrices over a p-adic field. Two compact subgroups `Γ₀`, `Γ₁` of the
unipotent group lie in one compact open subgroup `Γ`: by the Library theorem
`Langlands.GeneralLinear.upperUnipotentCompactContainment`, every compact subset of an upper
unipotent group lies in a compact open subgroup; apply it to the projections of
`Γ₀ ∪ Γ₁` to the two factors and take the product. Given compact open additive subgroups
`K₀`, `K₁`, the set `Γ • (K₀ + K₁)` is compact, as the image of `Γ × (K₀ + K₁)` under the
continuous action. The additive subgroup it generates lies in a compact open additive
subgroup (a lattice), contains the open `K₀`, so is open and hence closed, and is
therefore compact. It contains `K₀` and `K₁`, and it is stable under `Γ`, hence under
`Γ₀` and `Γ₁`. So the stabilized values of `HasLeviJacquetIntegral` and
`HasLeviSwappedJacquetIntegral` are unique (`HasActionStableIntegral.unique`). This
module records the argument and does not prove it in Lean.

## Sources

- W. Casselman, J. Shalika, *The unramified principal series of p-adic groups II. The
  Whittaker function*, Compositio Math. 41 (1980), 207–231
  (`casselman-shalika-1980-whittaker`): §2, printed pages 213–215. Lemma 2.2 (printed page
  214): there is a compact open `N₀ ⊆ N` such that the `ψ`-projection over `N₀` of every
  `K`-fixed vector of `I(χ)` has support in the open cell; Step (1) of its proof uses the
  exact sequence of restriction to the closed complement `G*` and the vanishing of the
  twisted Jacquet module `J(χ)_(ψ,N)`. Corollary 2.3 (printed page 215) evaluates the
  functional over suitably large compact open subgroups `N* ⊆ N`.
- F. Rodier, *Modèles de Whittaker des représentations admissibles des groupes réductifs
  p-adiques quasi-déployés*, author manuscript (`rodier-whittaker-author-manuscript`):
  Chapter V.2, Théorème 4 and its proof (PDF pages 36–41; the manuscript has no printed
  edition), the heredity of Whittaker models under parabolic induction, by an analysis of
  the `ψ`-distributions on the double cosets `UwP`.
- F. Shahidi, *On certain L-functions*, Amer. J. Math. 103 (1981), 297–355
  (`shahidi-1981-certain-l`): §3, printed pages 331–334. Proposition 3.1 (printed page
  332) states that the Jacquet integral converges and defines a nonzero Whittaker
  functional, entire in the parameter, with the proof referred to Casselman–Shalika;
  Theorem 3.1 (printed page 333) defines the local coefficient.
- F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for
  GL(n)*, Amer. J. Math. 106 (1984), 67–111 (`shahidi-1984-fourier`): the Jacquet integral
  (0.2), printed page 72; the standing hypotheses of §1 (equal ranks `m = n`, `w₀ = w_(n,n)`,
  `π₁` and `π₂` unitary, `π₂` supercuspidal), printed page 73; the decomposition
  `f = f₁ + f₂` and the stabilization remark after (1.1), printed page 78.
