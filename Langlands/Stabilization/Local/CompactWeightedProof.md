# Proof of the support property and the compact theta link (MW VIII.1.9 (2)–(3))

`Langlands.Stabilization.Local.CompactSystem.compactWeighted` proves
`CompactSystem.CompactWeightedStatement` of the module
`Langlands.Stabilization.Local.CompactWeighted`, the conjunction of
`SupportStatement` and `LinkStatement`. These are assertions (2) and (3) of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.1.9, printed pp. 954–955 (source
`moeglin-waldspurger-2016-twisted-stabilization-2`), in the linear algebra
setting of `Langlands.Stabilization.Local.CompactTheta`; the page
`CompactWeighted.md` explains the notation. The proof uses only the hypotheses of
the two statements: the recursion `C.Recursion` (VIII.1.9(1) for `cI`,
VIII.1.5(1) for `θ L`), the zero entries of `φ`, the expansion of `J` by the
forms `I L` (vol. 1, II.1.6), and, for (2), the compact support of `J`.

Throughout, `ι` is finite, so its order is well founded and
`induction G using WellFoundedLT.induction` proves a property of every `G` from
the same property of every `L < G`. Every class `x : (A G).Q` is
`(A G).classOf f` for a test function `f`, because `classOf` is the quotient map
`kernel.mkQ` (`classOf_surjective`). The recursion
`θ G (classOf f) = φ G f - ∑_{L < G} θ L (C.cφ L G f)` therefore determines
`θ G` from the `θ L` with `L < G`.

## Helper lemmas

* `saturation_mono`: `Ω ⊆ Ω'` implies `saturation M Ω ⊆ saturation M Ω'`, directly
  from the definition `{m • y | m ∈ M, y ∈ Ω}`.
* `classOf_surjective`: `Tests.classOf` is surjective (`Submodule.mkQ_surjective`).
* `recursion_unique`: two rows `θ`, `θ'` satisfying `C.Recursion φ` for the same
  `φ` are equal. By induction on `G`: for `x = classOf f`, the two recursions
  express `θ G x` and `θ' G x` as `φ G f` minus sums over `L < G` whose terms
  agree by the induction hypothesis. This is the uniqueness assertion of
  VIII.1.5 in this setting.
* `recursion_off`: if `φ L G = 0` whenever `¬ L ≤ G`, and `θ` satisfies
  `C.Recursion (φ L) θ`, then `θ K = 0` whenever `¬ L ≤ K`. By induction on `K`:
  for `x = classOf f` the recursion gives `θ K x = 0 - ∑_{K' < K} θ K' (…)`, and
  each `θ K'` with `K' < K` vanishes by the induction hypothesis, since `L ≤ K'`
  would give `L ≤ K`.

## Assertion (3): `link`

Let `C.Recursion J cI`, `φ`, `θ` and `I` be as in `LinkStatement`. By
`recursion_off`, `θ L K = 0` whenever `¬ L ≤ K`. Define the row
`R G = ∑_L (I L) ∘ (θ L G)`, the sum over all of `ι`.

1. `R G y = ∑_{L ≤ G} I L (θ L G y)`: the terms with `¬ L ≤ G` vanish, so the
   unrestricted sum equals the filtered one (`Finset.sum_filter_of_ne`).
2. Likewise `J G f = ∑_L I L (φ L G f)` over all of `ι`, from the hypothesis on
   `J` and the zero entries of `φ`.
3. `R` satisfies `C.Recursion J R`. For a test function `f`, exchanging the
   two finite sums (`Finset.sum_comm`) turns
   `J G f - ∑_{K < G} ∑_L I L (θ L K (C.cφ K G f))` into
   `∑_L I L (φ L G f - ∑_{K < G} θ L K (C.cφ K G f))`, using linearity of `I L`.
   By the recursion for `θ L`, the argument of `I L` is `θ L G (classOf f)`, so
   the whole expression is `R G (classOf f)`.

By `recursion_unique`, `cI = R`, and step 1 gives
`cI G x = ∑_{L ≤ G} I L (θ L G x)`.

The source argues by induction on $\tilde G$, applying (3) to the terms of (1),
exchanging the sums over $\tilde L_2\subset\tilde L_1$ and using VIII.1.5(1) and
II.1.6. The Lean proof does the same exchange of sums once, for the candidate row
`R`, and replaces the induction by the uniqueness of solutions of the recursion,
which is itself proved by induction.

## Assertion (2): `support`

Let `C.Recursion (J γ) (cI γ)` hold for every `γ`, and let each family
`γ ↦ J γ G` be `SupportedOnCompact M supp`. By induction on `G`, every family
`γ ↦ cI γ G` is `SupportedOnCompact M supp`. Given a class `x = classOf f`:

* the hypothesis on `J` gives a compact `Ω₀` with `J γ G f = 0` whenever `supp γ`
  misses `saturation M Ω₀`;
* for each `L < G` the induction hypothesis, applied to the class
  `C.cφ L G f : (A L).Q`, gives a compact `Ω L` with `cI γ L (C.cφ L G f) = 0`
  whenever `supp γ` misses `saturation M (Ω L)` (for `L` with `¬ L < G`, take
  `Ω L = ∅`; the family `Ω` is then obtained with `choose`).

Put `Ω = Ω₀ ∪ ⋃_{L < G} Ω L`, compact as a finite union of compact sets
(`IsCompact.union`, `Finset.isCompact_biUnion`). If `supp γ` misses
`saturation M Ω`, then by `saturation_mono` it misses `saturation M Ω₀` and every
`saturation M (Ω L)`, so in the recursion
`cI γ G (classOf f) = J γ G f - ∑_{L < G} cI γ L (C.cφ L G f)` every term
vanishes and `cI γ G x = 0`.

This is the induction of the source, which reduces (2) by means of (1) to the
corresponding property of $J^{\tilde G}_{\tilde M}(\boldsymbol\gamma,f)$; the Lean
statement takes that property of `J` as its hypothesis.

## Conclusion

`compactWeighted` is the pair `⟨support, link⟩`. The proof uses the axioms
`propext`, `Classical.choice` and `Quot.sound` only.
