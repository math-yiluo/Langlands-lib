# Uniqueness of the value of Δ_I

`Weil.deltaIChoiceValueEq` proves `Weil.DeltaIChoiceValueEqStatement` in
`WeilRelativeSteps`. For an admissible choice, every witness to `IsDeltaIValue`
gives the value of `deltaI`. The argument uses Langlands–Shelstad, *On the
definition of transfer factors* (1987), §§2.1–2.3 and §3.2.

The key lemma `IsDeltaIValue.unique_of_rootDatum` compares **two** values for
the same torus, splitting, a-data and `s_T`. It needs connected reductivity and
a root datum of the given maximal torus. It does not use the endoscopic
embedding or strong regularity. Here is how it handles the witnesses.

1. **a-data on the cover.** Let `p` be pullback on characters along
   `T_sc → T` and `R` the roots of `T`. Both extensions `B` and `B'` of
   the a-data satisfy `B (p α) = B' (p α) = a α` for `α ∈ R`.
   `pull_aData` verifies the two laws of §2.2 on `p(R)` by equivariance
   and additivity of pullback. `mem_pulled_roots` takes an actual root
   datum of `T_sc` and applies `scRootPullback` and `conjugatingIsoRoots`.
   Thus for **every** witness `h, e` of conjugacy, each root transported
   by `e` lies in `p(R)`. Values of the two extensions elsewhere play no role.

2. **Weyl and Tits representatives.** `canonicalTitsProduct` gives a section
   `n` with the product law of LS Lemma 2.1.A. By `titsWordComparison`
   and `simpleTitsComparison` it realizes the Weyl actions, contains every
   Tits lift appearing in either cocycle and is compatible with Galois
   transport. The proof uses the Weyl action of the actual lift. It only
   needs membership in this section, so it need not compare two chosen
   reduced words directly.

3. **Conjugators, isomorphisms and classes.** `Splitting.compare_classes`
   applies the comparison of LS (2.3) and Lemma 2.3.A. By
   `pinnedNormalizerCosets` the relative point `h⁻¹ h'` has the form
   `n(u) t` with `t` in the pinned torus. The isomorphisms `e, e'`
   act on points by the two conjugations. Their transported root labels
   therefore differ by the Weyl action of `u`. In the notation of
   `Splitting.factor`, let `A` be the a-data in the first labeling.
   `Splitting.comparisonPoint` is a torus point whose image in the cover
   is `h · factor(A,u) · h'⁻¹`. Multiplying the corrected representatives
   in the two orders gives the coboundary relation between the two
   splitting cocycles. The sign in the Tits product cancels by
   `A(-α) = -A(α)`. Thus the locally constant cocycles have equal classes
   in `TorusH1`, as required for `λ(T_sc)`.

4. **Pairing.** The two fixed dual elements have the same underlying
   restriction of `s_T`, hence agree. The evaluation in LS §3.2 is
   single-valued because `torusDuality` identifies `HasTorusValue` with
   evaluation of a pairing homomorphism. Evaluating at the equal classes
   and equal dual elements gives the same value.

Finally `isDeltaIValue_deltaI` supplies the second witness once any witness
exists. Applying the lemma with the root datum of the admissible choice
proves the stated equality. This argument makes no assertion about the
default branch of `deltaI` in the absence of a witness.

The proof uses `propext`, `Classical.choice` and `Quot.sound`.
