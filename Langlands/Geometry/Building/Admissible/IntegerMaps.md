# Admissible maps of enlarged buildings for an integer-valued valuation

`IntegerValuationBuildingData.IsAdmissibleEnlargedMap B B' f θ` expresses
admissibility for a homomorphism `f : G → H` and supplied building data
over the same integer-valued valuation `v` on `k`. In the setting of KP
Chapter 14, `k` is Henselian with perfect residue field. The definition
applies in particular when `k` is the maximal unramified extension of a
nonarchimedean local field. The domain and codomain of `θ` are the enlarged
buildings of `B` and `B'`.

- `map_smul` gives `θ(g · x) = f(g) · θ(x)` for the two rational-point
  actions.
- `apartment` uses a translated chart `g · Ã(S)` of `G`. It chooses a
  chart `h · Ã(S')` of `H` and a torus map `φ : S → S'` expressing
  containment of `f(g S g⁻¹)` in `h S' h⁻¹`. In these chart coordinates
  the value of the map at `x + w` is its value at `x` translated by
  `φ_* w` for every `w ∈ V(S)`. Both translations use
  `IntegerValuationBuildingData.enlargedTranslation`, which combines the
  reduced cocharacter quotient with the central character evaluations.

The two clauses give the integer-valuation version of
`ValuationBuildingData.IsAdmissibleEnlargedMap`. KP Lemma 14.2.1 gives
injectivity for a closed immersion.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
Definition 14.0.1, printed p. 490 (PDF p. 521), gives the two admissibility
clauses. Section 4.3.4 gives the translations of enlarged apartments.
Lemma 14.2.1, printed p. 495 (PDF p. 526), gives injectivity for closed
immersions. The corrections of 1 November 2024,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
leave Definition 14.0.1 and Lemma 14.2.1 unchanged.
