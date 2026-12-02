# Vanishing over the lisse locus at infinity from the constant coefficient case

The module `Langlands.Correspondence.Laumon.InfiniteChartLisseReduction` states two propositions
about `Langlands.Henniart.Laumon.InfiniteFourierLisseVanishingStatement` (module
`Langlands.Correspondence.Laumon.InfiniteChartAcyclicityInputs`): its case for the constant
coefficient `ℚ̄_ℓ` on the whole affine line, and the implication from that case to the general
statement. It states propositions and proves nothing.

The notation is that of `KernelAcyclicity` and its Markdown, section "The chart at infinity":
`k` is a finite field, `ℓ ≠ char k` a prime, `ψ : k → ℚ̄_ℓ = PadicAlgCl ℓ` an additive
character, `A` and `A'` the source and dual affine lines, `D` and `D'` their projective
completions, `K` a bounded constructible complex on `A`, `B̄_K[1]` the shifted extended kernel on
`D × D'`, and `infiniteFourierChartVanishingCycles ℓ ψ K` its vanishing cycles on the strict
chart of `D × D'` at `∞'`, a complex on the special fibre `D × s̄_∞'`.
`infiniteFourierLisseSpecialOpen k U` is the open `U × s̄_∞'` of that special fibre.

## Statements

| Declaration | Content | Source |
| --- | --- | --- |
| `InfiniteFourierUnitVanishingStatement` | for every finite field `k`, prime `ℓ ≠ char k` and character `ψ ≠ 1`, the pullback of `infiniteFourierChartVanishingCycles ℓ ψ (𝟙_ _)` along the inclusion of `infiniteFourierLisseSpecialOpen k ⊤` is zero, where `𝟙_ _` is the monoidal unit of the bounded constructible complexes on `A` | Katz–Laumon 1985, Théorème (2.4.4), printed p. 160. Laumon 1987, Théorème (1.3.1.2) and Remarque (1.3.1.3), printed p. 146 |
| `InfiniteFourierLisseVanishingReductionStatement` | `InfiniteFourierUnitVanishingStatement` implies `InfiniteFourierLisseVanishingStatement` | Laumon 1987, Proposition (2.3.3.1)(i), printed p. 161 (see the notes) |

Both are `Prop`-valued definitions in universe `u`, in the namespace `Langlands.Henniart.Laumon`.

The sources are N. Katz and G. Laumon, *Transformation de Fourier et majoration de sommes
exponentielles*, Publ. Math. IHÉS 62 (1985), and G. Laumon, *Transformation de Fourier,
constantes d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987). Page
numbers are those printed on the pages of the articles, as in the Markdown of
`InfiniteChartAcyclicityInputs`.

**Notes on the statements.**

- The monoidal unit `𝟙_ (Dᵇc((fourierLine k).left)⟦Λ⟧)` is the constant complex `ℚ̄_ℓ` on `A`
  in degree `0`, and `infiniteFourierLisseSpecialOpen k ⊤` is `A × s̄_∞'`. So
  `InfiniteFourierUnitVanishingStatement` is, mathematically, the case `K = ℚ̄_ℓ`, `U = A` of
  `InfiniteFourierLisseVanishingStatement`, with the same binders and the hypothesis `ψ ≠ 1`.
  The module does not derive one from the other in Lean (that would need the lissity hypothesis
  for the cohomology sheaves of the unit).
- For `K = ℚ̄_ℓ` the kernel `B̄_ℚ̄ℓ` is the extension by zero of `Lψ(xx')` from `A × A'` to
  `D × D'`, and the statement asks for the local acyclicity of the second projection
  `D × D' → D'` relative to it at the points of `A × ∞'`. Katz and Laumon (2.4.4) prove the
  universal strong local acyclicity of the projection `A × D' → D'` relative to the extension
  by zero of `Lψ(xy)` to `A × D'` for torsion coefficients (finite local rings of residue
  characteristic `ℓ`), by an Artin–Schreier covering (Lemme (2.4.2)) and a factorization into a
  radicial surjective morphism and a smooth morphism near `∞` (printed pp. 158–159). Laumon's
  Remarque (1.3.1.3) records the vanishing cycles consequence for the adic kernel. In the
  perverse formulation of Proposition (2.3.3.1)(i), the constant input is `ℚ̄_ℓ[1]`, a lisse
  sheaf in degree `−1`. Restriction and vanishing cycles commute with shifts, so undoing
  this input shift gives the vanishing for the degree-zero constant input. The Lean statement
  uses the pro-étale functor `vanishingCycles`.
- `InfiniteFourierLisseVanishingReductionStatement` is an implication between two propositions.
  Laumon derives (2.3.3.1)(i) directly from his Théorème (1.3.1.2), printed p. 146, which rests on
  Katz–Laumon (2.4.4). The implication stated here reduces the general case to the constant
  coefficient instead: over `U × D'`, the kernel `B̄_K` is the kernel `B̄_ℚ̄ℓ` twisted by the
  pullback of `K|_U`, whose cohomology sheaves are lisse, and vanishing cycles are compatible
  with such a twist.

Like `KernelAcyclicity`, the module switches off the weil-conjectures instances
`CategoryTheory.sfbRegularAbMonoidal`, `CategoryTheory.sfbRegularAbSymmetric` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, and uses
`HasDerivedCategory.ofIsGrothendieckAbelian` as a local instance, so that the derived categories
and the functors in the statements are those of `KernelAcyclicity`.
