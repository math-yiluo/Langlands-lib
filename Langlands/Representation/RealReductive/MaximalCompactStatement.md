# Maximal compactness of the Cartan fixed subgroup

The module `Langlands.Representation.RealReductive.MaximalCompactStatement` states,
and does not prove, that the subgroup fixed by the Cartan involution of a linear real
reductive group is a maximal compact subgroup.

## The statement

`Langlands.RealReductive.MaximalCompactStatement.{u, v} : Prop` says: for every ring
`𝔸 : Type u` that is a finite-dimensional real algebra carrying its module topology
(`[Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
[IsModuleTopology ℝ 𝔸]`), every topological group `G : Type v`, and every structure
`R : Langlands.RealReductive.RealReductiveGroup 𝔸 G`,

```
Langlands.CompactIwasawa.IsMaximalCompact R.maximalCompact
```

holds. The binders are exactly the parameters of `RealReductiveGroup`, so the
statement covers every linear real reductive group of the module
`Langlands.Representation.RealReductive.Basic`, with no further hypothesis (no inner
type, no connectedness).

The two notions it combines:

- `R.maximalCompact`, defined in `Langlands.Representation.RealReductive.Basic`, is the
  subgroup `K = {g ∈ G : θ g = g}` fixed by the Cartan involution
  `θ = R.cartan`, which is induced by `R.cartanUnits : u ↦ (u†)⁻¹` through the
  embedding `R.toUnits : G →* 𝔸ˣ`. So `g ∈ K` exactly when
  `(R.toUnits g)†⁻¹ = R.toUnits g`, that is, when `R.toUnits g` is `†`-unitary
  (`RealReductiveGroup.mem_maximalCompact_iff_cartanUnits` and
  `RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self`). The name of the
  definition anticipates the present statement; the definition itself asserts neither
  compactness nor maximality.
- `Langlands.CompactIwasawa.IsMaximalCompact K` (module
  `Langlands.Global.InfinitePlaceLeviIwasawaBaseChange`) is the conjunction of
  `IsCompact (K : Set G)` and `∀ L : Subgroup G, IsCompact (L : Set G) → K ≤ L → L = K`:
  `K` is compact and every compact subgroup of `G` containing `K` equals `K`.

## Sources and comparison

- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988,
  `wallach-1988-real-reductive-groups-i` (SHA-256
  `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`; PDF page =
  printed page + 20). In 2.1.1 (printed p. 42) a real reductive group is a finite
  covering `G` of an open subgroup `G₀` of `G_ℝ = G_ℂ ∩ GL(n, ℝ)`, where `G_ℂ` is the
  zero set in `GL(n, ℂ)` of complex polynomials real on `M_n(ℝ)`, is a subgroup and is
  stable under `g ↦ g*`; the involution is `θ(g) = (g⁻¹)*`. In 2.1.5 (printed p. 44)
  Wallach sets `K₀ = {g ∈ G₀ : θ(g) = g}`, observes `K₀ = G₀ ∩ O(n)`, hence compact,
  and proves (Lemma) that `K₀ × 𝔭 → G₀`, `(k, X) ↦ k exp X`, is a surjective
  diffeomorphism. Wallach states compactness there; maximality is not stated in 2.1.5.
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
  Representations of Reductive Groups*, 2nd ed., AMS, 2000,
  `borel-wallach-2000-continuous-cohomology-2nd-ed` (SHA-256
  `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`; PDF page =
  printed page + 19). In 0.3.3 (printed p. 5) a Cartan involution of a real reductive
  group `G` is an involutive automorphism whose fixed point set is a maximal compact
  subgroup and which is the inversion on the split component, and `K × 𝔰 → G`,
  `(k, x) ↦ k exp x`, is an isomorphism of analytic manifolds. The present statement
  is the first of these two properties for `θ(g) = (g†)⁻¹`.

Differences of scope, all of them deliberate:

- *Linear groups only.* `RealReductiveGroup` is Wallach's definition with trivial
  covering (`G = G₀`), so the statement concerns Wallach's `K₀` in `G₀`; finite
  coverings of `G₀` are outside it.
- *Algebra with involution instead of matrices.* `(𝔸, †)` replaces
  `(M_n(ℝ), transpose)`. The left regular representation of `𝔸`, in an orthonormal
  basis for the positive form `⟨x, y⟩ = Tr(L_{x† y})`, turns `†` into the transpose
  and the hull into the real points of a transpose-stable real algebraic group, so the
  data are Wallach's with `n = dim_ℝ 𝔸`, and Wallach's linear data are those of the
  structure with `𝔸 = M_n(ℝ)` (the comparison in
  `Langlands/Representation/RealReductive/Basic.md` gives both directions in detail).
  Under this dictionary `R.maximalCompact` is `K₀`.
- *No connected-type hypothesis.* Borel–Wallach assume by default (0.3.1, printed
  p. 5) that `G` is of connected type; the statement makes no such assumption, and the
  argument below does not need it.

## Why it holds

This module contains no proof. The mathematical argument is Wallach's.

- *Compactness.* The hull is the zero set in `𝔸ˣ` of finitely or infinitely many
  polynomial functions, which are continuous, so it is closed in `𝔸ˣ`; the image of
  `G` is an open, hence closed, subgroup of the hull, so `R.toUnits` is a closed
  embedding (`RealReductiveGroup.isClosed_hull`, `RealReductiveGroup.isClosedEmbedding`,
  already proved in `Langlands.Representation.RealReductive.Basic`). `K` is the inverse image of the `†`-unitary group
  `{u : u† u = 1}`, which is closed and bounded (for the norm
  `‖x‖² = Tr(L_{x† x})` given by positivity, `‖u‖² = dim_ℝ 𝔸` on it), hence compact.
  This is Wallach's `K₀ = G₀ ∩ O(n)`.
- *Maximality.* Every `g ∈ G` factors as `g = k a` with `k ∈ K` and `a ∈ G` such that
  `R.toUnits a` is `†`-self-adjoint and positive definite: the positive square root
  `a` of `g† g` lies in the hull because the hull is cut out by polynomials and
  `t ↦ (g† g)^t` stays in it (Wallach's argument with `f_j(exp 2mX) = 0` in the proof
  of Lemma 2.1.5), and it lies in `G` because `t ↦ (g† g)^{t/2}`, `t ∈ [0, 1]`, is a
  path from `1` in the hull and the image of `G` is open in the hull. If `L ⊇ K` is a
  compact subgroup and `g = k a ∈ L`, then `a = k⁻¹ g ∈ L`, so all powers `aᵐ`,
  `m ∈ ℤ`, lie in a compact set; a positive definite element with bounded powers in
  both directions has all eigenvalues `1`, so `a = 1` and `g = k ∈ K`.

For matrix realizations the Library already has these two steps:
`Langlands.Group.MatrixCartanInvolution.isCompact_cartanUnitary` (compactness of the
unitary inverse image under a closed embedding) and
`Langlands.Group.MatrixPolarCompact.maximalCompactOfClosedPolar` (module
`Langlands.Group.ClosedPolarCompact`: maximality from a closed embedding into
`GL (Fin n) 𝕜` and polar factors `g = k a` with `k` unitary and `a` positive
semidefinite). `Langlands.Group.InternalPolarFactors.maximalCompactOfPolynomialStarClosed`
gives the result for a polynomially defined, star-closed matrix group itself. Applied
to the left regular realization of `G`, they reduce the statement to the polar
factorization inside the open subgroup `G` described above.
