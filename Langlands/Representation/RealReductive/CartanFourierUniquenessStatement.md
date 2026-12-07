# Fourier uniqueness on groups `C × ℝ^k` with `C` compact

The module `Langlands.Representation.RealReductive.CartanFourierUniquenessStatement`
states, and does not prove, that a continuous integrable function on a commutative
group `L ≅ C × ℝ^k` is determined by its Fourier coefficients, for `C` compact and
second countable with continuous unitary characters separating its points. It is
item S14.8 of the design note `notes/representation/real-reductive-groups-design.md`
(work package WP14), where it is the last step of the separation of regular orbital
integrals by tempered characters.

## The statement

`Langlands.RealReductive.CartanFourierUniquenessStatement.{u, v} : Prop` says: for

- every commutative topological group `L : Type u` with its Borel σ-algebra
  (`[CommGroup L] [TopologicalSpace L] [IsTopologicalGroup L] [MeasurableSpace L]
  [BorelSpace L]`),
- every compact, second countable commutative topological group `C : Type v`
  (`[CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  [SecondCountableTopology C]`),
- every `k : ℕ` and every isomorphism of topological groups
  `e : L ≃ₜ* C × Multiplicative (Fin k → ℝ)` (Mathlib's `ContinuousMulEquiv`; the
  vector group `ℝ^k` is written multiplicatively),

if the continuous unitary characters of `C` separate its points,

```
∀ c : C, c ≠ 1 → ∃ χ : PontryaginDual C, χ c ≠ 1,
```

then for every Haar measure `μ` on `L` (`[μ.IsHaarMeasure]`) and every `F : L → ℂ`
that is continuous and `μ`-integrable,

```
(∀ η : PontryaginDual L, ∫ x, F x * (((η x)⁻¹ : Circle) : ℂ) ∂μ = 0) → F = 0.
```

Here `PontryaginDual L` is Mathlib's group `L →ₜ* Circle` of continuous homomorphisms
to the unit circle, so `η` runs over the continuous unitary characters of `L`, and the
integral is the Fourier coefficient `∫_L F η⁻¹ dμ`. Since `|η⁻¹| = 1`, the integrand is
integrable. The conclusion does not depend on the choice of `μ`, and `e` is used only
through its existence.

## Comparison with the design note and the sources

The design note's S14.8 reads: let `L` be an abelian Lie group with a continuous
isomorphism `L ≅ C × ℝ^k`, `C` compact, and `F` a continuous integrable function on
`L`; if `∫_L F η⁻¹ = 0` for every continuous unitary character `η` of `L`, then `F = 0`.
The Lean statement differs in two points, both deliberate.

- *No Lie structure; second countability and separation of points instead.* The note's
  `C` is a compact abelian Lie group, that is, a torus times a finite abelian group. The
  Lean statement allows any compact, second countable commutative topological group `C`
  and assumes that its continuous unitary characters separate points. A compact Lie
  group has finitely many components, each a second countable manifold, so it is second
  countable; second countability makes Haar measures on `C × ℝ^k` unique up to a
  scalar in Mathlib's form (step 1 below). Every compact abelian Lie group satisfies this
  hypothesis: the characters `t ↦ e^{i⟨n, X⟩}` (`t = exp X`, `n` in the dual lattice)
  separate the points of a torus, and the characters of a finite abelian group separate
  its points. The hypothesis holds for every compact Hausdorff commutative group by the
  Peter–Weyl theorem, which Mathlib does not contain; assuming it keeps the statement
  provable from Mathlib's Stone–Weierstrass theorem. For the consumer the hypothesis
  is checked on the group itself: the compact part `T̃ ⊆ T × ℂˣ` of the `ρ`-cover of a
  Cartan subgroup is a compact commutative group of matrices, whose elements are
  simultaneously diagonalizable, so the diagonal entries and the coordinate `z` give
  characters separating points.
- *`ℝ^k` as `Fin k → ℝ`.* The vector group is `Fin k → ℝ` with its product topology,
  written multiplicatively through `Multiplicative` so that `C × ℝ^k` is a commutative
  group in the same notation as `L`.

The design note applies the statement to `L = H̃ = T̃ × A_H`, the `ρ`-cover of a
θ-stable Cartan subgroup `H = T A_H` of `⁰G` (items D14.2 and S14.1 (b) of the note):
`T̃` is compact and the cover splits over the vector group `A_H`. In the note's S14.9,
the Fourier coefficients of the invariant integral `F_f^H` are combinations of
tempered character pairings (S14.7), so they vanish, and this statement gives
`F_f^H = 0`. That is the step "the Fourier transform of the extended function
determines it" of Harish-Chandra's induction over Cartan subgroups, carried out in the
stable form by D. Shelstad, *Characters and inner forms of a quasi-split group over ℝ*,
Compositio Math. 39 (1979), 11–45, `shelstad-1979-characters-inner-forms-quasi-split`,
Lemma 5.3 and its proof, printed pp. 40–41.

Source for the compact part: N. R. Wallach, *Real Reductive Groups I*, Academic Press,
1988, `wallach-1988-real-reductive-groups-i` (PDF page = printed page + 20), 7.A.4.1,
printed p. 277: for a compact torus `T` with Lie algebra `𝔱` and the lattice
`Γ = ker(exp)`, the characters of `T` are `t^μ = e^{iμ(H)}` (`t = exp H`) for the
`μ ∈ 𝔱*` with `μ(Γ) ⊆ 2πℤ`; with `f^(μ) = ∫_T f(t) t^{−μ} dt`, the Plancherel
theorem for `T` is formula (3), `k₀ = δ`, that is, `f(1) = Σ_μ f^(μ)` for smooth
`f`. In particular a smooth function on `T` whose Fourier coefficients all vanish is
zero.

## Why it holds

This module contains no proof. The argument the statement is designed for:

1. Transport along `e`. The image of `μ` under `e` is a Haar measure on
   `C × ℝ^k`, hence a positive multiple of the product of a Haar measure on `C` and
   Lebesgue measure on `ℝ^k` (uniqueness of Haar measure in a second countable locally
   compact group, Mathlib's `MeasureTheory.Measure.isMulLeftInvariant_eq_smul`). The continuous unitary
   characters of `C × ℝ^k` include the products `χ(c) e^{2πi⟨w, x⟩}`, `χ` a
   character of `C` and `w ∈ ℝ^k`. So one may assume `L = C × ℝ^k` with the product
   measure.
2. The vector part. For a character `χ` of `C`, put
   `G_χ(x) = ∫_C F(c, x) χ(c)⁻¹ dc`. By Fubini `G_χ` is integrable on `ℝ^k`, it is
   continuous (`C` is compact and `F` continuous), and its Fourier transform vanishes
   by hypothesis. Fourier inversion at continuity points without integrability of the
   transform, in the form of Mathlib's `Real.tendsto_integral_gaussian_smul'` (Gaussian
   summation), gives `G_χ = 0`.
3. The compact part. For fixed `x`, the function `c ↦ F(c, x)` is continuous on `C`
   and orthogonal to every character of `C`. The characters span a unital
   star-subalgebra of `C(C, ℂ)` (they are closed under products, and `χ̄ = χ⁻¹`) that
   separates points by hypothesis, so it is dense by the Stone–Weierstrass theorem
   (Mathlib's `ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints`).
   Hence `∫_C F(c, x) g(c) dc = 0` for every continuous `g`, in particular for
   `g = F(·, x)‾`, and `F(·, x) = 0` because a Haar measure on a compact group has full
   support.
