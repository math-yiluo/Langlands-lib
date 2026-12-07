# The structure of `GL_n(ℝ)`, `GL_n(ℂ)` and `U(p, q)` as linear real reductive groups

The module `Langlands.Representation.RealReductive.Instances.GeneralLinearStructure`
states, and does not prove, the identifications of the fixed subgroup `K` of the Cartan
involution, the group `⁰G`, the standard split component `S` and the Lie algebra for the
Library's instances of the general linear groups, and of `⁰G` for the instances of the
unitary groups `U(p, q)`. It contains one declaration,
`Langlands.RealReductive.GeneralLinearStructureStatement : Prop`, and no auxiliary
definitions.

## The objects

All four notions are the Library's, for a linear real reductive group
`R : RealReductiveGroup 𝔸 G` in a finite-dimensional real algebra `𝔸` with positive
involution `†`:

- `R.maximalCompact` (module `Langlands.Representation.RealReductive.Basic`): the subgroup
  `K = {g | θ g = g}` fixed by the Cartan involution `θ`, where
  `R.toUnits (θ g) = (R.toUnits g)†⁻¹`. By
  `RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self`, `g ∈ K` if and only if
  `(R.toUnits g)† * R.toUnits g = 1`.
- `R.lieAlgebra : LieSubalgebra ℝ 𝔸` (module
  `Langlands.Representation.RealReductive.LieAlgebra`): the `X ∈ 𝔸` with `exp (t X)` in the
  image of `G` for every real `t` (`RealReductiveGroup.mem_lieAlgebra`), with the commutator
  bracket.
- `R.splitComponent : Subgroup G` (module
  `Langlands.Representation.RealReductive.SplitComponent`): `S = exp 𝔰`, the image under
  `R.exp` of `R.lieSplitComponent = 𝔭 ∩ 𝔷(𝔤)`, the elements `X` of the Lie algebra with
  `X† = X` that commute with the whole Lie algebra
  (`RealReductiveGroup.mem_lieSplitComponent_iff_commute`).
- `R.zeroGroup : Subgroup G` (same module): `⁰G`, the `g` with `χ(g)² = 1` for every
  continuous homomorphism `χ : G →* ℝˣ`; equivalently `|χ(g)| = 1` for all such `χ`
  (`RealReductiveGroup.mem_zeroGroup_iff_abs`). It depends only on the topological group
  `G`.

The instances are:

- `glReal n` and `glComplex n` (module
  `Langlands.Representation.RealReductive.Instances.GeneralLinear`) on
  `Langlands.GeneralLinear n ℝ = (Matrix (Fin n) (Fin n) ℝ)ˣ` and
  `Langlands.GeneralLinear n ℂ = (Matrix (Fin n) (Fin n) ℂ)ˣ`, with `𝔸 = M_n(ℝ)`, resp.
  `M_n(ℂ)` viewed as a real algebra, `†` the transpose, resp. the conjugate transpose, and
  `toUnits` the identity (`glReal.toUnits_apply`, `glComplex.toUnits_apply`);
- `unitaryGroup n p` (module `Langlands.Representation.RealReductive.Instances.Unitary`):
  the unitary group of `X ↦ J X* J` on `Unit → M_n(ℂ)` with
  `J = signatureMatrix n p = diag(1_p, -1_{n-p})`, that is `U(p, n - p)` for `p ≤ n` and
  `U(n)` for `n ≤ p`, with the subspace topology of the units;
- `clozelNoncompactUnitary n` (same module): the case `J = signatureMatrix n (n - 1)`, the
  group `U(n - 1, 1)` on the carrier `(ClozelRealPlace.noncompactInvolution n).unitary` of
  the noncompact real place of the Clozel unitary groups.

## The statement

`GeneralLinearStructureStatement` is: for every `n : ℕ`, the conjunction of (a)–(d) below.
Here `g` ranges over the group and `↑g` is its underlying matrix.

(a) `GL_n(ℝ)`, for `glReal n`:

1. `g ∈ (glReal n).maximalCompact ↔ (↑g).transpose * ↑g = 1`: `K = O(n)`. Equivalently,
   by Mathlib's `Matrix.mem_orthogonalGroup_iff'`, `↑g ∈ Matrix.orthogonalGroup (Fin n) ℝ`;
   since orthogonal matrices are invertible, the image of `K` in `M_n(ℝ)` is Mathlib's
   orthogonal group.
2. `g ∈ (glReal n).zeroGroup ↔ |(↑g).det| = 1`.
3. `g ∈ (glReal n).splitComponent ↔ ∃ r : ℝ, 0 < r ∧ ↑g = r • 1`: `S` is the group of
   positive real scalar matrices.
4. `(glReal n).lieAlgebra = ⊤`: the Lie algebra is all of `M_n(ℝ)`.

(b) `GL_n(ℂ)`, for `glComplex n`:

1. `g ∈ (glComplex n).maximalCompact ↔ (↑g).conjTranspose * ↑g = 1`: `K = U(n)`;
   equivalently, by Mathlib's `Matrix.mem_unitaryGroup_iff'`,
   `↑g ∈ Matrix.unitaryGroup (Fin n) ℂ`.
2. `g ∈ (glComplex n).zeroGroup ↔ ‖(↑g).det‖ = 1`, with the absolute value of the complex
   determinant.
3. `g ∈ (glComplex n).splitComponent ↔ ∃ r : ℝ, 0 < r ∧ ↑g = r • 1`, with `r` real (the
   scalar action of `ℝ` on the real algebra `M_n(ℂ)`): `S` is the group of positive *real*
   scalar matrices, not of all nonzero complex ones.
4. `(glComplex n).lieAlgebra = ⊤`: the Lie algebra is all of `M_n(ℂ)`, as a real Lie
   algebra (of real dimension `2n²`).

(c) For every `p : ℕ`, `(unitaryGroup n p).zeroGroup = ⊤`: `⁰G = G` for `U(p, n - p)`, and
for `U(n)` when `n ≤ p`.

(d) `(clozelNoncompactUnitary n).zeroGroup = ⊤`: `⁰G = G` for `U(n - 1, 1)`.

The fixed subgroups `K` of `unitaryGroup n p` and `clozelNoncompactUnitary n` are
identified in `Langlands.Representation.RealReductive.Instances.Unitary`
(`unitaryGroup_mem_maximalCompact_iff`, `unitaryGroup_maximalCompact_eq_top`,
`clozelNoncompactUnitary_maximalCompact`); the statement does not repeat them.

*The case `n = 0`.* Every item is asserted for `n = 0` as well, and holds there without
change: `M_0(F)` has a single element, so each of the groups is trivial, every subgroup in
the statement is the whole group, and each right-hand side holds for the unique element
(`det` of the empty matrix is `1`, and `↑g = r • 1` for `r = 1`). No item needs `0 < n`.

## Why it holds

The module contains no proof. The arguments are the following.

*The fixed subgroup.* By `glReal.cartan_val` and `glComplex.cartan_val`, `θ g = (g⁻¹)ᵀ`,
resp. `(g⁻¹)*`, so `θ g = g` if and only if `gᵀ g = 1`, resp. `g* g = 1`; this is
`RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self` with `glReal.dagger_apply`,
`glComplex.dagger_apply` and `toUnits` the identity.

*The Lie algebra.* For every matrix `X` and real `t`, `exp (t X)` is invertible, with
inverse `exp (-t X)`, so it lies in the image of `G = GL_n(F)`, the whole unit group;
hence every `X` lies in the Lie algebra (`RealReductiveGroup.mem_lieAlgebra`).

*The split component.* By the previous item `𝔤 = M_n(F)`. For `n ≥ 1` its centre, the
matrices commuting with every matrix, is `F · 1` (for `F = ℂ`, commuting with all complex
matrices forces a complex scalar). Its `†`-fixed part is `ℝ · 1` in both cases: real
scalars are symmetric, and `(c · 1)* = c̄ · 1`. So `𝔰 = ℝ · 1`, and
`exp (t · 1) = eᵗ · 1` runs over the positive real scalar matrices as `t` runs over `ℝ`.

*`⁰G` for `GL_n`.* The map `g ↦ |det g|` is a continuous homomorphism `G → ℝˣ`, so
`g ∈ ⁰G` gives `|det g|² = 1`, that is `|det g| = 1`. Conversely let `χ : GL_n(F) → ℝˣ` be
a continuous homomorphism and `n ≥ 1`. Since `ℝˣ` is abelian, `χ` is trivial on the
commutator subgroup, which is `SL_n(F)` for the infinite fields `F = ℝ, ℂ`; so
`χ = ψ ∘ det` for a homomorphism `ψ : Fˣ → ℝˣ`, continuous because `det` has the
continuous section `a ↦ diag(a, 1, …, 1)`. The determinant maps `{|det g| = 1}` into
`{z ∈ Fˣ : |z| = 1}`, which is `{±1}` for `F = ℝ` and the circle for `F = ℂ`. For `F = ℝ`,
`ψ(±1)² = ψ(1) = 1`. For `F = ℂ`, `ψ` maps the compact group of the circle into a compact
subgroup of `ℝˣ`, which is contained in `{±1}`, so `ψ(z)² = 1` there. In both cases
`χ(g)² = 1` whenever `|det g| = 1`. Wallach's form `det(g)² = 1` for `GL(n, ℝ)` is the same
condition.

*`⁰G = G` for `U(p, q)`.* Let `χ : U(p, q) → ℝˣ` be a continuous homomorphism. It maps the
compact subgroup `K` into a compact subgroup of `ℝˣ`, hence into `{±1}`, so `χ²` is trivial
on `K`. The function `χ²` takes values in `ℝ_{>0}` and, as a continuous homomorphism of Lie
groups, is smooth; its differential is a Lie algebra homomorphism from `𝔤 = 𝔲(p, q)` to
the abelian Lie algebra `ℝ`, so it vanishes on `[𝔤, 𝔤] = 𝔰𝔲(p, q)`. The space `𝔭` of
Hermitian elements of `𝔲(p, q)` consists of block matrices `[[0, B], [B*, 0]]` of trace
zero, so `𝔭 ⊆ 𝔰𝔲(p, q)`, and `χ²` is trivial on `exp 𝔭`. By the Cartan decomposition
`U(p, q) = K exp 𝔭` (Wallach 1988, Lemma 2.1.5, printed p. 44), `χ² = 1` on the whole
group. Equivalently, `U(p, q)` modulo its derived group `SU(p, q)` is the compact circle
of determinants, and `⁰G` contains the derived group and every compact subgroup. For
`n ≤ p` the group `unitaryGroup n p` is `U(n)`, which is compact (its `K` is the whole
group, `unitaryGroup_maximalCompact_eq_top`), and the first step alone suffices. Item (d)
is the case `p = n - 1` on the carrier `(ClozelRealPlace.noncompactInvolution n).unitary`.

## Sources and comparison

- N. R. Wallach, *Real Reductive Groups I*, Pure and Applied Mathematics 132, Academic
  Press, 1988, `wallach-1988-real-reductive-groups-i` (SHA-256
  `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`; PDF page = printed
  page + 20).
  - 2.1.1 and Examples 2.1.2 (1), (3) and (7), printed pp. 42–43: `GL(n, ℝ)`, `GL(n, ℂ)`
    (inside `GL(2n, ℝ)` as the commutant of multiplication by `i`) and
    `U(p, q) = GL(n, ℂ) ∩ O(2p, 2q)` are real reductive groups with Cartan involution
    `θ(g) = (g⁻¹)*`; `K` is the fixed subgroup of `θ` (2.1.5, printed p. 44).
  - 2.2.1–2.2.2, printed p. 48: the standard split component `𝔰 = 𝔭 ∩ 𝔷(𝔤)`,
    `S = exp 𝔰`, the set `X(G)` of continuous homomorphisms `G → ℝˣ`, and
    `⁰G = {g ∈ G : χ(g)² = 1 for all χ ∈ X(G)}`.
  - Examples 2.2.3, printed p. 49: for `GL(n, ℝ)`, `𝔰 = ℝI`, `S = {aI : a > 0}` and
    `⁰G = {g : det(g)² = 1}`; for `GL(n, ℂ)`, `S` as for `GL(n, ℝ)` and
    `⁰G = {g : |det(g)| = 1}`; "for all of the other examples in 2.1.2, `G = G⁺ = ⁰G`",
    which includes `U(p, q)` (Example 2.1.2 (7)).
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations
  of Reductive Groups*, 2nd ed., Mathematical Surveys and Monographs 67, AMS, 2000,
  `borel-wallach-2000-continuous-cohomology-2nd-ed` (SHA-256
  `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`; PDF page = printed
  page + 19), 0.1.6, printed p. 2: `X(G)` is the group of continuous homomorphisms of `G`
  into `ℝ*` and `⁰G = ⋂_{χ ∈ X(G)} ker |χ|`, a normal subgroup containing the derived
  group and all compact subgroups of `G`.

Differences from the sources:

- *Realization of `GL(n, ℂ)` and `U(p, q)`.* Wallach realizes `GL(n, ℂ)` inside
  `GL(2n, ℝ)` with the transpose; the instance `glComplex n` uses `M_n(ℂ)` as a real algebra
  with the conjugate transpose, and `unitaryGroup n p` uses `Unit → M_n(ℂ)` with the
  placewise conjugate transpose. In a real orthonormal basis of `ℂⁿ = ℝ²ⁿ` the conjugate
  transpose becomes the transpose, so the two realizations have the same `θ`, `K`, `𝔤`,
  `𝔰`, `S` and `⁰G`; in particular Wallach's `K = GL(n, ℂ) ∩ O(2n)` is `U(n)`.
- *Form of the items.* Each item about `K`, `⁰G` or `S` is stated as a membership
  equivalence for every element of the group, and the Lie algebra items as equalities of
  real Lie subalgebras; Wallach states them as equalities of sets.
- *The parameter `p`.* Wallach's `U(p, q)` has `p + q = n`. The instance `unitaryGroup n p`
  is defined for every `p : ℕ`, with `q = n - p` and the group `U(n)` when `n ≤ p`; item (c)
  covers every `p`.
- *`n = 0`.* Wallach's examples tacitly have `n ≥ 1`; the statement includes `n = 0`,
  where every group is trivial and every item holds (see above).
