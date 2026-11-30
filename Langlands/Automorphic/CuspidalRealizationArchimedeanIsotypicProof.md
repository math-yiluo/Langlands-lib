# The closure of a cuspidal representation of `GL_n` is isotypic at the archimedean place: proof

Module `Langlands.Automorphic.CuspidalRealizationArchimedeanIsotypicProof`, namespace
`Langlands.Automorphic.DivisionHeckeClass`. It proves the Library statement
`Langlands.Automorphic.DivisionHeckeClass.CuspidalRealizationArchimedeanIsotypicStatement`
(module `Langlands.Automorphic.CuspidalRealizationArchimedeanIsotypicStatement`) as the theorem
`cuspidalRealizationArchimedeanIsotypic`. Its axioms are `propext`, `Classical.choice` and
`Quot.sound`.

In words: for a number field `F` with compact adele quotient `F \ 𝔸_F` and a cuspidal
realization `S` of `GL_n`, `n = r + 1`, trivial on the positive split centre, any two irreducible
closed `GL_n(F_∞)`-invariant subspaces `W₁`, `W₂` of `V_S = cuspidalRealizationClosure F r S`
are related by a linear isometric equivalence `W₁ ≃ₗᵢ[ℂ] W₂` intertwining the actions of
`GL_n(F_∞)`.

The proof does not use the tensor factorization `V_S ≅ π_∞ ⊗̂ π^∞` described in the statement's
Markdown. It uses only that `V_S` is irreducible under `GL_n(𝔸_F)` and that `GL_n(𝔸_F)` is the
product of the commuting subgroups `GL_n(F_∞)` and `GL_n(𝔸_{F,f})`, together with the general
Hilbert-space result `Langlands.Analysis.exists_linearIsometryEquiv_of_le_of_commute` (module
`Langlands.Representation.Unitary.IrreducibleIntertwining`).

## Notation

As in the statement's module, `G` is `GroupScheme.GeneralLinear.groupScheme (Fin n)
(CommRingCat.of F)`, `H = Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)` is `L²([G])`,
`π = RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG` is the right
regular representation of `G(𝔸_F)` on `H` (with `hG` the connected reductivity of `GL_n`),
`T = canonicalTorus F G`, `i = canonicalComponent F G`, and
`J = RestrictionSplitCentre.canonicalL2Equiv F G` identifies `L²` of the positive-torus quotient
of `i` with `H`. The module declares the same local instances as the statement's module
(`IsAffine`, `Smooth`, `LocallyOfFiniteType` for `G` and the `AddCommGroup` structures on the
Library's function spaces).

## Step 1: `V_S` is an irreducible subrepresentation of `π`

`isIrreducibleSubrepresentation_cuspidalRealizationClosure`: if `S` is trivial on the split
centre then `Langlands.Analysis.IsIrreducibleSubrepresentation π V_S`.

1. The canonical split component is a central split torus with a splitting
   `e : T ≅ splitTorus (Spec F) I` for a finite `I` (`isSplitComponent_canonicalComponent`);
   character restriction is injective with finite-index range
   (`canonical_characterRestrict_injective`, `canonical_finiteIndex`), and Haar measure on the
   norm-one points is right invariant (`normOneHaarRightInvariant`).
2. Triviality on the split centre gives positive-central descent of every form of `S`
   (`DiscreteHeckeIsolation.hasPositiveDescent_of_isTrivialOnSplitCentre`). The Library theorem
   `GroupSchemeFunctions.generalLinearCuspidalRealizationSummand` (Getz–Hahn, Theorem 9.7.3),
   applied with `parabolicDynamic`, then gives a closed subspace `P` of the cuspidal subspace
   `C = fullAEL2CuspidalSubmodule …` of `L²` of the positive quotient, and a linear map
   `Φ : S.Space → C`, such that `P` is a nonzero closed subspace invariant under the right
   action `ρ = fullAEL2CuspidalBoundedRightAction …` with no closed invariant subspaces other
   than `0` and `P`, `Φ f` is the `L²` class of the form `f` (`IsGeneralLinearFormClass`), and
   the closure of the range of `Φ` is `P`.
3. Let `L = J ∘ (C ↪ L²)`, a linear isometry `C → H`. It intertwines `ρ` and `π`
   (`canonicalL2Equiv_rightAction`, with `haarQuotientMeasureRightInvariant`), and it is a closed
   embedding.
4. The set of `φ ∈ H` that are classes of forms of `S` in the sense of
   `IsCanonicalGeneralLinearFormClass` is exactly the range of `L ∘ Φ`: a class of a function is
   unique (`IsGeneralLinearFormClass.unique`), and `J` is bijective. This set is already a
   subspace, so its span is itself, and since `L` is a closed embedding the closure of
   `L(range Φ)` is `L(closure (range Φ)) = L(P)`. Hence `V_S = L(P)`.
5. `L(P)` is closed (closed embedding), nonzero (`L` is injective and `P ≠ 0`) and
   `π`-invariant (`L` intertwines). If `U ≤ L(P)` is a closed `π`-invariant subspace, then
   `U = L(L⁻¹ U)`, and `L⁻¹ U ≤ P` is closed and `ρ`-invariant, hence `0` or `P`; so `U = 0` or
   `U = L(P)`.

## Step 2: the factorization `GL_n(𝔸_F) = GL_n(F_∞) · GL_n(𝔸_{F,f})`

`infiniteInclusion F r : InfiniteAdelicGL F n →* AdelicGroupPoints F G` is the inclusion of
`GL_n(F_∞)` through the matrix model (`GroupScheme.GeneralLinear.affinePointsEquiv`, inverted)
and `AdelicGroupPoints.ofInfinite`; by definition, `π` composed with it is
`canonicalL2InfiniteAction F r`. The finite-adelic factor enters through
`AdelicGroupPoints.ofFinite`.

* `infiniteInclusion_commute`: the images of the two factors commute
  (`AdelicGroupPoints.factors_commute`).
* `exists_infiniteInclusion_mul`: every `g ∈ G(𝔸_F)` is `infiniteInclusion h * ofFinite k`, with
  `h` the matrix of the archimedean projection `AdelicGroupPoints.infinite F G g` and
  `k = AdelicGroupPoints.finite F G g` (`ofInfinite_eq_pair`, `ofFinite_eq_pair`, `pair_mul`,
  `pair_projections`).

## Step 3: conclusion

`cuspidalRealizationArchimedeanIsotypic_aux` applies
`Langlands.Analysis.exists_linearIsometryEquiv_of_le_of_commute` to the representation `π`, which
preserves norms (`GeneralLinearGroupPoints.norm_canonicalL2RightAction`), the irreducible
subrepresentation `V_S` of Step 1, the homomorphisms `infiniteInclusion F r` and
`ofFinite` with the two facts of Step 2, and the subspaces `W₁, W₂ ≤ V_S`, irreducible for
`π ∘ infiniteInclusion = canonicalL2InfiniteAction F r`. That theorem gives the required
`u : W₁ ≃ₗᵢ[ℂ] W₂`. Its argument: some translate of `W₁` by the finite-adelic factor is not
orthogonal to `W₂`, because the closed span of all these translates is a nonzero closed
`GL_n(𝔸_F)`-invariant subspace of `V_S`, hence all of `V_S`; and two irreducible subspaces that
are not orthogonal for an operator commuting with `GL_n(F_∞)` are equivalent by Schur's lemma.

The main theorem `cuspidalRealizationArchimedeanIsotypic` introduces the data of the statement
and applies `cuspidalRealizationArchimedeanIsotypic_aux`.

## Sources

The irreducibility of `V_S` is the Library theorem
`GroupSchemeFunctions.generalLinearCuspidalRealizationSummand`, which follows J. R. Getz,
H. Hahn, *An Introduction to Automorphic Representations*, Springer, 2024, Theorem 9.7.3. The
comparison of irreducible subspaces is the module
`Langlands.Representation.Unitary.IrreducibleIntertwining`, which follows G. B. Folland, *A
Course in Abstract Harmonic Analysis*, second edition, 2015, Theorem 3.5 (Schur's lemma).
