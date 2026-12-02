# The Speh cuspidal support from the Speh shape of every cuspidal datum

`Langlands.Automorphic.DiscreteHeckeIsolation.generalLinearResidualSpehCuspidalSupportReduction`
proves `GeneralLinearResidualSpehCuspidalSupportReductionStatement.{uV}` for every carrier universe
`uV`. That statement is the implication

`GeneralLinearResidualSpehDatumStatement → GeneralLinearResidualSpehCuspidalSupportStatement.{uV}`.

The hypothesis says this. Whenever an automorphic realization `Q` of a noncuspidal discrete
summand of `L²([GL_{r+1}])` is a finite induced constituent of cuspidal data `T i`, the multiset
of the classes `⟨n i, [T i]⟩` is the Speh multiset `⟨d, [S ⊗ χ_i]⟩`, `i < m`. Here `m > 1`, `S` is
cuspidal and trivial on the positive split centre, and `χ_i = spehBlockCharacter F m i`. This is
Mœglin–Waldspurger 1989, Théorème (ii) with §II.3 and Section III, read at the finite places
together with the uniqueness of the cuspidal support (Jacquet–Shalika 1981, Theorem (4.4)). The
conclusion asks for such `m`, `d` and `S`, with a spectral presentation `Q₀` of `S` in the carrier
universe `uV` whose finite local components are irreducible and admissible. `Q` must be a finite
induced constituent of the `m` twists `Q₀ ⊗ χ_i`, taken in the order `i = 0, …, m - 1`.

The proof has no analytic input beyond the hypothesis. It takes some cuspidal datum of `Q` from
the Library, applies the hypothesis to that datum, and then moves the finite induced constituent
to the Speh datum. Throughout, the local constituents `A_v`, the finite exceptional set and the
embeddings into `Q` stay the same. Only the clause "`A_v` is a subquotient of the normalized
induced representation" changes, at each finite place `v` separately.

## Route of the Lean proof

1. **Some cuspidal datum.** `Langlands.Global.cuspidalSupportExistence.{0}` (Langlands 1979,
   Proposition 2, "only if"; Getz–Hahn, Theorem 10.7.1) gives `k`, ranks `n i` with
   `∑ (n i + 1) = r + 1`, cuspidal realizations `T i` of `GL_{n i + 1}` and presentations `Ps i`
   with irreducible admissible finite local components. `Q` is a finite induced constituent of
   these data (`IsFiniteInducedConstituent hn Ps h Q`).

2. **The Speh multiset.** The hypothesis, applied to this datum, gives `m > 1`, `d` and `S`
   trivial on the positive split centre, with equal multisets of positive-rank cuspidal classes.
   `Fin.univ_val_map` writes both multisets as lists of values, and
   `Langlands.Classification.exists_equiv_of_ofFn_eq` turns their equality into a bijection
   `e : Fin k ≃ Fin m` with `⟨n i, [T i]⟩ = ⟨d, [S ⊗ χ_(e i)]⟩`. Comparing cardinalities gives
   `k = m`. Every `n i` is then `d`, and reindexing the rank sum along `e` gives
   `∑_{i < m} (d + 1) = r + 1`.

3. **A presentation of `S` in the universe `uV`.**
   `exists_presentation_hasIrreducibleAdmissibleComponents` combines
   `cuspidalIrreducibleAdmissibleFiniteSliceExistence` (a finite slice of `S` with irreducible
   admissible local components) with `CuspidalOperatorRealization.exists_presentation_of_finiteSlice`
   (a presentation in universe `0` with these components). It then lifts the carriers to `uV` by
   `CuspidalSpectralPresentation.universeLift`. Irreducibility and admissibility survive the lift by
   `universeLift_localComponent_isIrreducible_iff` and `universeLift_localComponent_isAdmissible_iff`.
   The twisted presentations `Q₀ ⊗ χ_i` and their irreducible admissible components come from the
   target statement itself (`heckeDeterminantTwist`, `heckeDeterminantTwist_hasIrreducibleAdmissibleComponents`).

4. **Moving the constituent.** `isFiniteInducedConstituent_of_perm_class_eq` moves a finite induced
   constituent of data `T i` to any data `T' i` such that, after a permutation `e` of the labels,
   `⟨m (e i), [T (e i)]⟩ = ⟨m' i, [T' i]⟩`. The two families of presentations may live in
   different carrier universes. Equal ranks give `m' = m ∘ e`, which is substituted. Equal classes
   at equal rank give `[T (e i)] = [T' i]`. The step composes the two moves below. It is applied
   with `e⁻¹`, the target data being the twists `S ⊗ χ_i` with the presentations `Q₀ ⊗ χ_i`.

   * **Reordering the blocks** (`isFiniteInducedConstituent_permute`). At a finite place `v`, the
     local components of the presentations are irreducible and admissible. By
     `Parabolic.WholeLeviConjugacyProof.permutedProducts`, their normalized product and the
     reordered product have the same Jordan–Hölder factors. The module `WholeLeviConjugacyProof`
     derives this from the irreducible two-factor case of Zelevinsky 1980, Theorem 1.9, by
     adjacent transpositions. Both products have finite length
     (`Parabolic.WholeLeviConjugacyProof.productInduced_finiteLength`). So
     `Classification.HeadDetectingCount.isSubquotient_of_haveSameJordanHolderFactors` carries the
     irreducible smooth subquotient `A_v` of the first product to the second.
     `SmoothRep.isSubquotient_iff_representation` passes between bundled smooth representations
     and plain representations. This step is `isSubquotientOf_normalizedProductInduced_permute`
     (bundled factors), then `isSubquotientOf_canonicalNormalizedProductInduced_permute` (plain
     factors), then `isSubquotientOf_canonicalNormalizedProductInduced_reorder`. The last is
     stated with the literal block shapes `⟨k, fun i => m i + 1, …⟩` and
     `⟨k, fun i => m (e i) + 1, …⟩` used by `IsFiniteInducedConstituent`.

   * **Replacing blocks by equivalent ones** (`isFiniteInducedConstituent_of_isoClass_eq`).
     `nonempty_localComponent_equiv_of_isoClass_eq` shows that presentations of two equivalent
     cuspidal realizations, in any two carrier universes, have equivalent irreducible local
     components. The isomorphism of realizations comes from `CuspidalOperatorRealization.isoClass_eq_iff`.
     Transporting the first presentation along it (`CuspidalSpectralPresentation.transport`) changes
     no local class (`transport_localComponent_isoClass`). Two presentations of one realization
     have equivalent irreducible local components (`CuspidalSpectralPresentation.nonempty_localComponent_equiv`).
     Normalized induction carries blockwise equivalences to an equivalence of the induced
     representations (`PadicField.TopologicalData.normalizedProductInducedEquiv`), and
     `StableTwist.isSubquotientOf_of_equiv_left` moves the subquotient `A_v` along it.

5. **Assembly.** The output is `k`, `d`, the rank identity, `S`, `Q₀` and its components, `1 < k`,
   the triviality of `S` on the split centre, and the moved constituent.

## Technical remarks

The local statements are made for the canonical p-adic topology of the completions
`padicField v`. The section on local components declares the canonical matrix topology on
`GL_n(F_v)` (`canonicalGeneralLinearTopology`) as a local instance, the topology of the
correspondence category `AutomorphicObject (padicField v)`, as `CuspidalSupportStatement` does.
In the reordering step the local factors are passed in the form used by `IsFiniteInducedConstituent`,
`(localComponent v).padicObject … |>.obj.representation`, and the goal is beta-reduced first. Then
the reordered product matches the definition without unfolding the automorphic local components.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup.
  22 (1989), 605–674 (`moeglin-waldspurger-1989-residual-spectrum`): Théorème, p. 606; §II.3,
  pp. 647–649; Section III, pp. 649–664. These are sources of the hypothesis
  `GeneralLinearResidualSpehDatumStatement`; the proof here does not use them otherwise.
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic forms
  II*, Amer. J. Math. 103 (1981) (`jacquet-shalika-1981-euler-ii`), Theorem (4.4), p. 809:
  uniqueness of the cuspidal support, part of the formulation of the hypothesis.
- R. P. Langlands, *On the notion of an automorphic representation. A supplement to the
  preceding paper*, Proc. Sympos. Pure Math. 33, part 1, 1979, pp. 203–207
  (`langlands-1979-notion-automorphic-representation`), Proposition 2, p. 204; and J. R. Getz and
  H. Hahn, *An Introduction to Automorphic Representations*, Springer, 2024
  (`getz-hahn-2024-automorphic-representations`), Theorem 10.7.1, p. 286: existence of a
  cuspidal support (step 1, through `cuspidalSupportExistence`).
- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II. On irreducible
  representations of GL(n)*, Ann. Sci. ÉNS (4) 13 (1980), 165–210 (`zelevinsky-1980-induced-ii`),
  Theorem 1.9, p. 174: its two-factor case underlies `permutedProducts` (step 4).
