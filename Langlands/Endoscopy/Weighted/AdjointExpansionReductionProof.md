# Proof of the descent of associated cocharacters, given the adjoint expansion

Module `Langlands.Endoscopy.Weighted.AdjointExpansionReductionProof`, namespace
`Langlands.Endoscopy.Weighted.GradedNilpotent`.

The theorem `adjointExpansionReduction : AdjointExpansionReductionStatement.{u}` proves the
following implication. Assume `AdjointUnipotentExpansionStatement` (the first-order adjoint
expansion of a dynamic unipotent subgroup), `AssociatedCocharacterDataStatement` (associated
cocharacter data over a separable closure) and `AmbientBracketSurjectivityStatement`. Then
`FixedNegativeCentralizerCocharacterStatement` holds. That statement asks for the following: given
a nilpotent `X` in the grade `r` of a tame action `a` of `μ_m` on a connected reductive `G` over a
finite field `k`, find a cocharacter `χ` of `G₀ = C°` over `k` such that `X` has weight `2` for
`χ ≫ ι` and has no negative centralizer for it. Here `j : C ⟶ G` represents the fixed points and
`ι = identityComponentι C ≫ j`. The route is the descent step in Waldspurger's proofs of
Lemmes 2.9.2 and 2.10.2.

The file also proves `smul_mem_lieWeightSpace_of_isFixed`: the adjoint action of a rational point
fixed by an action preserves the weight spaces of the action.

## The proof

Let `L = AlgebraicClosure k`. It is separably closed and, since `k` is perfect, Galois over `k`.
Let `p` be the characteristic of `k`.

1. **Associated data.** `AssociatedCocharacterDataStatement` gives a cocharacter `φ` of `G_L`
   with `IsAssociatedCocharacterData k L G X φ`.
2. **A `μ_m`-fixed conjugate** (`exists_identityComponent_comp_eq_innerIso`). For some
   `w ∈ U(φ)(L)`, the conjugate `Int(w) ∘ φ` is `ψ ≫ ι_L` for a cocharacter `ψ` of `(C°)_L`.
3. **Descent to `k`** (`exists_cocharacter_baseChange_mem_parabolicConjugateFamily`). Several
   facts make this lemma applicable: `C°` is connected reductive
   (`FiniteOrderFixed.isConnectedReductive_of_diagonalizableAction`), `ι` is a closed immersion,
   and the Galois transports of `φ` are `P(φ)(L)`-conjugates of `φ` (the fourth property of the
   data). The lemma gives `χ₁ : 𝔾_m ⟶ C°` over `k` with `χ₁_L ≫ ι_L = Int(g) ∘ φ` for some
   `g ∈ P(φ)(L)`. By `Dynamic.exists_mem_unipotent_comp_innerIso_hom_eq` the point `g` may be
   taken in `U(φ)(L)`; call it `u`. So `φ₁ := χ₁ ≫ ι` satisfies `(φ₁)_L = Int(u) ∘ φ`
   (`Dynamic.baseChangeCocharacter_comp`).
4. **The weight-two part over `L` and its descent.** Let `Y = u • X_L`. It has weight `2` for
   `(φ₁)_L` (`smul_mem_weightSpace_innerIso`) and no negative centralizer
   (`noNegativeCentralizer_innerIso`). Moreover `X_L - Y ∈ 𝔤(≥ 3; (φ₁)_L)`
   (`sub_smul_mem_weightAtLeast_of_mem_unipotent`, from the first part of the adjoint expansion).
   By `weightTwo_descent`, `X ∈ 𝔤(≥ 2; φ₁)`, and every weight-two leading term of `X` has no
   negative centralizer for `φ₁`.
5. **The leading term lies in the grade.** The image of `φ₁` is fixed by `a`
   (`act_comp_eq_of_isRepresentedBy`). So `exists_leading_mem_lieWeightSpace`, applied to
   `V = grade a r`, gives `X₂ ∈ grade a r ∩ 𝔤(2; φ₁)` with `X - X₂ ∈ 𝔤(≥ 3; φ₁)`. The same lemma
   gives every vector of `V ∩ 𝔤(≥ n; φ₁)` a leading term in `V ∩ 𝔤(n; φ₁)`. Also,
   `Ad(ι v)` preserves `V` for `v ∈ C°(k)`, because `ι v` is fixed by `a`
   (`smul_mem_lieWeightSpace_of_isFixed`).
6. **Surjectivity in the grade.** For `i ≥ 1` and `y ∈ V ∩ 𝔤(i + 2; φ₁)`,
   `AmbientBracketSurjectivityStatement` for `(φ₁, X₂)` gives `z ∈ Lie(G)` with `⁅z, X₂⁆ = y`.
   Then `grade_bracket_lift` gives such a `z` of `χ₁`-weight `i` in `Lie(C°)`.
7. **Successive approximation** (`exists_unipotent_smul_eq_of_bracket_surjective`, with both
   parts of the adjoint expansion for `ι` and `χ₁`). It gives `v ∈ U(χ₁)(k)` with
   `ι(v) • X₂ = X`.
8. **Conclusion.** Let `χ = χ₁ ≫ Int(v)`. Then `χ ≫ ι = φ₁ ≫ Int(ι v)`
   (`comp_innerIso_hom_comp`). So `X = ι(v) • X₂` has weight `2` for `χ ≫ ι` and no negative
   centralizer for it, by `smul_mem_weightSpace_innerIso` and `noNegativeCentralizer_innerIso`.

## Supporting modules

- `Langlands.Endoscopy.Weighted.FixedAssociatedConjugate` (step 2), built on
  `Langlands.Endoscopy.Weighted.RootsOfUnityTwist`,
  `Langlands.GroupScheme.Dynamic.UnipotentFixedConjugate`,
  `Langlands.GroupScheme.Dynamic.UnipotentExponent` and
  `Langlands.GroupTheory.FilteredTorsorFixedPoint`.
- `Langlands.Endoscopy.Weighted.ParabolicConjugateDescent` (step 3).
- `Langlands.Endoscopy.Weighted.WeightTwoDescent` (steps 4 and 8).
- `Langlands.Endoscopy.Weighted.GradeWeightCompatibility` (step 5).
- `Langlands.Endoscopy.Weighted.AdjointSuccessiveApproximation` (step 7).

The main theorem raises `maxRecDepth` to `16384` and `maxHeartbeats` to `4000000`. It uses only the
axioms `propext`, `Classical.choice` and `Quot.sound`.
