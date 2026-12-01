# The Jacobian criterion for a hypersurface in a standard smooth algebra: proof

The module `Langlands.RingTheory.Smooth.HypersurfaceJacobianSmoothProof` proves the
proposition `Langlands.RingTheory.HypersurfaceJacobianSmoothStatement.{u, v}` of the module
`Langlands.RingTheory.Smooth.HypersurfaceJacobianSmoothStatement`. Its main theorem is

```lean
theorem Langlands.RingTheory.HypersurfaceJacobianSmooth.hypersurfaceJacobianSmooth :
    HypersurfaceJacobianSmoothStatement.{u, v}
```

In words: let `A` be a standard smooth `R`-algebra of relative dimension `n + 1`, `h ∈ A` and
`q` a prime of `A` with `h ∈ q` such that `1 ⊗ dh ≠ 0` in `κ(q) ⊗_A Ω_{A/R}`. Then there is
`g ∉ q` such that `A_g / (h)` is a standard smooth `R`-algebra of relative dimension `n`. This
is the hypersurface case of the Jacobian criterion of the Stacks Project, Definition 10.137.5
(tag 00T6) and Lemma 10.137.15 (tag 00TE). The theorem uses no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`.

## Route

The statement's Markdown page derives the result by writing down an explicit standard smooth
presentation of `A_g / (h)`. The Lean proof does not build a presentation. It uses Mathlib's
characterization `Algebra.IsStandardSmooth.iff_exists_basis_kaehlerDifferential`
(`Mathlib.RingTheory.Smooth.StandardSmoothOfFree`): a finitely presented `R`-algebra `S` is
standard smooth if and only if `H¹(S/R) = 0` and `Ω_{S/R}` has a basis consisting of
differentials `ds_i`. The relative dimension is then read off from the rank of `Ω_{S/R}` by
`Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth`
(`Mathlib.RingTheory.Smooth.StandardSmoothCotangent`), which holds for nontrivial `S`.

## The quotient by one element (section `Quotient`)

Throughout, `P` is an `R`-algebra, `b` a basis of `Ω_{P/R}` indexed by `K`, `f ∈ P` and
`S = P / (f)`. The lemmas use the conormal sequence
`(f)/(f²) → S ⊗_P Ω_{P/R} → Ω_{S/R} → 0` of Mathlib (`KaehlerDifferential.kerCotangentToTensor`,
`KaehlerDifferential.mapBaseChange` and their exactness
`KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange`), and the basis
`Algebra.TensorProduct.basis S b` of `S ⊗_P Ω_{P/R}` obtained by base change.

- `tmul_D_mul`: `1 ⊗ d(t f) = t̄ · (1 ⊗ df)` in `S ⊗_P Ω_{P/R}`, by the Leibniz rule and
  `f̄ = 0` in `S`.
- `ker_algebraMap_quotient`: the kernel of `P → S` is `(f)`.
- `basis_repr_one_tmul`: the `k`-coordinate of `1 ⊗ x` in the base-changed basis is the image
  in `S` of the `k`-coordinate of `x` in `b`.
- `exists_eq_smul_of_mapBaseChange_eq_zero`: every element of the kernel of
  `S ⊗_P Ω_{P/R} → Ω_{S/R}` has the form `t̄ · (1 ⊗ df)`. By exactness it is the image of an
  element of `(f)/(f²)`; that element is the class of some `t f`, and `tmul_D_mul` computes
  its image.
- `kerCotangentToTensor_injective`: if the `k₀`-coordinate of `df` in `b` is a unit of `P`,
  the conormal map `(f)/(f²) → S ⊗_P Ω_{P/R}` is injective. An element of `(f)/(f²)` is the
  class of some `t f`; if its image `t̄ · (1 ⊗ df)` vanishes, its `k₀`-coordinate `t̄ · ū`
  (with `u` the unit coordinate) vanishes, so `t̄ = 0`, i.e. `t = s f`, and `t f = s f²` lies
  in `(f)²`.
- `exists_basis_quotient` (for finite `K`): under the same unit hypothesis, `Ω_{S/R}` has a
  basis `b'` indexed by `{k // k ≠ k₀}` with `b' k = map(b k)`, the image of `b k` under
  `Ω_{P/R} → Ω_{S/R}` (`KaehlerDifferential.map`). The basis is built with
  `Module.Basis.mk`. Linear independence: the vectors `1 ⊗ b k` for `k ≠ k₀` are linearly
  independent in `S ⊗_P Ω_{P/R}`, and their span meets the kernel of
  `S ⊗_P Ω_{P/R} → Ω_{S/R}` only in `0`, since an element `t̄ · (1 ⊗ df)` of the kernel whose
  `k₀`-coordinate `t̄ · ū` is zero has `t̄ = 0`; `LinearIndependent.map` transfers the
  independence. Spanning: `S ⊗_P Ω_{P/R} → Ω_{S/R}` is surjective, and the image of
  `1 ⊗ df` is `d(f̄) = 0`. Expanding `1 ⊗ df` in the base-changed basis expresses
  `ū · map(b k₀)` through the vectors `map(b k)` with `k ≠ k₀`, and `ū` is a unit.
- `isStandardSmoothOfRelativeDimension_quotient`: let `P` be formally smooth and finitely
  presented over `R`, let every vector of `b` be a differential `dx`, let `K` be finite with
  `n + 1` elements, let the `k₀`-coordinate of `df` be a unit and `(f) ≠ P`. Then `S` is
  standard smooth of relative dimension `n` over `R`. Here `S` is finitely presented as the
  quotient by a finitely generated ideal (`Algebra.FinitePresentation.quotient`).
  `H¹(S/R) = 0` follows from `kerCotangentToTensor_injective` and Mathlib's
  `Algebra.FormallySmooth.kerCotangentToTensor_injective_iff`, which for formally smooth `P`
  and surjective `P → S` identifies injectivity of the conormal map with `H¹(S/R) = 0`. The
  basis `b'` of `exists_basis_quotient` consists of differentials, because the image of
  `b k = dx` is `d(x̄)` (`KaehlerDifferential.map_D`), so
  `Algebra.IsStandardSmooth.of_basis_kaehlerDifferential` gives standard smoothness. `S` is
  nontrivial because `(f) ≠ P`, and its `Ω_{S/R}` has rank `|{k // k ≠ k₀}| = n`, so
  `iff_of_isStandardSmooth` gives relative dimension `n`.

## The main theorem

`hypersurfaceJacobianSmooth` takes `R`, `A`, `n`, `h`, `q` and the hypotheses of the
statement.

1. `A` is nontrivial, since it has the prime ideal `q`. As a standard smooth algebra it has,
   by `Algebra.IsStandardSmooth.iff_exists_basis_kaehlerDifferential`, a basis `b` of
   `Ω_{A/R}` indexed by a type `I` and consisting of differentials. `I` is finite, and
   comparing `rank_eq_card_basis b` with
   `Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential` gives `|I| = n + 1`.
2. Some coordinate `b.repr (dh) k₀` lies outside `q`. Otherwise every coordinate of `dh`
   maps to `0` in `κ(q)` (`Ideal.algebraMap_residueField_eq_zero`), so all coordinates of
   `1 ⊗ dh` in the base-changed basis `Algebra.TensorProduct.basis κ(q) b` of
   `κ(q) ⊗_A Ω_{A/R}` vanish, and `1 ⊗ dh = 0`, against the hypothesis. The theorem takes
   `g = b.repr (dh) k₀`, so `g ∉ q`.
3. Let `P = A_g`. Since `Ω_{A_g/R}` is the localization of `Ω_{A/R}` at the powers of `g`,
   `Module.Basis.ofIsLocalizedModule` turns `b` into a basis `b'` of `Ω_{A_g/R}` with
   `b' k = map(b k)`, again consisting of differentials (`KaehlerDifferential.map_D`), and
   with coordinates `b'.repr (map x) k = (b.repr x k) / 1`. Hence the `k₀`-coordinate of
   `d(h/1)` is the image of `g`, a unit of `A_g`
   (`IsLocalization.Away.algebraMap_isUnit`).
4. The ideal `q A_g` is prime because `q` is disjoint from the powers of `g`
   (`IsLocalization.isPrime_of_isPrime_disjoint`,
   `Ideal.disjoint_powers_iff_notMem_of_isPrime`), and it contains `h/1`; so
   `(h/1) ≠ A_g`.
5. `A_g` is formally smooth and finitely presented over `R`: like every standard smooth
   algebra, `A` is, and Mathlib's instances carry both properties to the localization
   `Localization.Away g`; Lean finds them by instance search. Applying `isStandardSmoothOfRelativeDimension_quotient` with
   `P = A_g`, the basis `b'`, the index `k₀`, `f = h/1` and `|I| = n + 1` shows that
   `A_g / (h/1)` is standard smooth of relative dimension `n` over `R`.
