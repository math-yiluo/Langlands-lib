# Density of the smooth compactly supported families in Arthur's space (proof)

Module `Langlands.Global.SymmetricFamilyDensityProof`.

`Langlands.Global.symmetricFamilyDensity` proves `Langlands.Global.SymmetricFamilyDensityStatement`
(module `Langlands.Global.AdelicSpectralTransformInputs`) with no hypotheses. The statement and the
theorem have no universe parameters. Lean reports the axioms `propext`, `Classical.choice` and
`Quot.sound`.

The statement concerns a finite family of presented parabolics `P i = M i ⋉ U i` of a connected
reductive group over a number field, with a maximal compact subgroup `K` satisfying
`P i(𝔸) K = G(𝔸)`, Iwasawa-compatible Haar measures, coordinates `e i` on `X^*(P i) ⊗ ℝ` and
weights `β i`. It also fixes enumerations `T i i'` of the Weyl sets from `P i` to `P i'`, whose
coordinate changes preserve Lebesgue measure, and operators `Mop i i' t` satisfying
`IsImaginaryIntertwiningOperator`. The space `symmetricFamilySpace` consists of the families
`(F i)` of `L²` functions from the imaginary axis to the induced Hilbert spaces with
`F i' (wλ) = M(w, λ) F i (λ)` for almost every `λ`. In it, the complex span of the families
admitting an `IsSmoothCompactFamily` presentation has topological closure the whole space. Such a family is
given almost everywhere by finite sums of smooth compactly supported scalar functions times fixed
square-integrable inducing forms.

[Statement](AdelicSpectralTransformInputs.md)

## Proof

The proof is a single term. It applies the Library's conditional density theorem to the Library
proofs of its five premises:

```lean
symmetricFamilyDensityBridge MainTermFamily.intertwiningImaginaryUnitarity intertwiningCocycle
  MainTermFamily.intertwiningSquareIntegrableExpansion inducedRestrictionMemLp
  intertwiningRepresentativeIndependence
```

All names are in the namespace `Langlands.Global`.

* `symmetricFamilyDensityBridge` (module `AdelicSymmetricFamilyDensity`) proves
  `SymmetricFamilyDensityBridgeStatement`. This statement is the implication from the five
  premises below to `SymmetricFamilyDensityStatement`, with the binders of the target unchanged.
* `MainTermFamily.intertwiningImaginaryUnitarity` (module `LocalWavePacketMainTermFamilyProof`)
  proves `IntertwiningImaginaryUnitarityStatement`. Finite meromorphic expansions of `M(w, λ)` in
  square-integrable inducing forms have continued coefficients holomorphic on the imaginary
  axis, and at imaginary parameters the continued expansions have the same inner products as the
  forms they come from. The theorem applies
  `intertwiningImaginaryUnitarity_of_inputs` to the imaginary isometry, to
  `inducedInnerProductGram` and to the root hyperplane result. The isometry is derived from the
  continued adjunction, the cocycle relation and meromorphic continuation in universe `0`.
  (The module `LocalWavePacketMainTermLimitProof` has a declaration of the same short name in
  another namespace; the qualified name above fixes the one used.)
* `intertwiningCocycle` (module `AdelicIntertwiningCocycleProof`) proves
  `IntertwiningCocycleStatement.{u}` for every universe `u`; the bridge uses it at `u = 0`. It
  applies `intertwiningCocycle_of_inputs` to `eisensteinFunctionalEquation`,
  `intertwiningMeromorphicContinuation`, `eisensteinPointwiseContinuation` and
  `eisensteinGenericInjectivity`.
* `MainTermFamily.intertwiningSquareIntegrableExpansion` (module
  `LocalWavePacketMainTermFamilyProof`) proves `IntertwiningSquareIntegrableExpansionStatement`.
  For `φ ∈ A^2_P`, `M(w, λ)φ` is a finite sum of meromorphic scalar functions times elements of
  `A^2_Q`, with one domain of holomorphy containing the imaginary axis. The theorem applies
  `intertwiningSquareIntegrableExpansionReduction` to the square integrability of the regular
  values obtained from `intertwiningUniformAutomorphy`, to meromorphic continuation in universe
  `0` and to the unitarity theorem of the previous item.
* `inducedRestrictionMemLp` (module `AdelicInducedRestrictionMemLp`) proves
  `InducedRestrictionMemLpStatement`. Every `φ ∈ A^2_P` restricts to an element
  `(k, m) ↦ φ(m k)` of the weighted `L²` space on `K × M(F) \ M(𝔸)` that defines the induced
  Hilbert space.
* `intertwiningRepresentativeIndependence` (module `AdelicIntertwiningRepresentativeProof`)
  proves `IntertwiningRepresentativeIndependenceStatement`. Two Weyl conjugations from `P` to `Q`
  with the same action on parameters give the same intertwining operator.

The argument of the bridge is described on its page,
[AdelicSymmetricFamilyDensity](AdelicSymmetricFamilyDensity.md); the premises enter it as
follows.

1. By `Langlands.Analysis.topologicalClosure_span_smooth_smul_eq_top` and
   `Langlands.Analysis.PiLp.topologicalClosure_span_single_eq_top` (module
   `Langlands.Analysis.HilbertDensityCriteria`), the product of the weighted `L²` spaces is
   densely spanned by families with one nonzero component `x ↦ c(x) h`. Here `c` is smooth and
   compactly supported and `h` is the class of one square-integrable inducing form; the
   induced Hilbert space is the closed span of these classes.
2. Each generator is symmetrized over the Weyl sets with the weights `n_{P_i}^{-1}`. The
   expansion premise writes each operator applied to `h` as a finite sum of coefficients
   holomorphic on the imaginary axis times square-integrable inducing forms. The restriction
   premise puts the restrictions of these forms in `L²`. Every component of the symmetrized
   family is thus a smooth compactly supported combination, so the family satisfies
   `IsSmoothCompactFamily`.
3. `map_comp_of_isImaginaryIntertwiningOperator` (module
   `AdelicImaginaryIntertwiningProperties`) composes the operators on the imaginary axis. It uses
   the expansion, cocycle, representative-independence and restriction premises, and it makes
   the symmetrized family an element of `symmetricFamilySpace`.
4. `inner_map_map_of_isImaginaryIntertwiningOperator` (same module) shows that each operator
   preserves inner products. It uses the unitarity, restriction and expansion premises. With
   the counting identity `Σ_j |T(i₀, j)| / n_{P_j} = 1` (`sum_card_row_div_eq_one`), the
   bridge's `inner_symmetrized_eq` shows that the symmetrized family and the generator have the
   same inner product with every symmetric family.
5. `Langlands.Analysis.subset_topologicalClosure_span_of_inner_eq` turns these pairing
   identities into density. A symmetric family orthogonal to the closed span of the smooth
   compactly supported symmetric families is orthogonal to every generator, hence zero. The
   closure of that span is therefore the whole of `symmetricFamilySpace`.

## Sources

* J. Arthur, *An introduction to the trace formula*, in *Harmonic Analysis, the Trace Formula,
  and Shimura Varieties*, Clay Mathematics Proceedings 4 (2005), §7, Theorem 7.2(b), printed
  p. 35 (PDF p. 47 of the proceedings volume). Here Arthur defines the space `L̂_𝒫` of families
  `F_P : i𝔞_P^* → H_P` with `F_{P'}(sλ) = M(s, λ) F_P(λ)` and norm
  `Σ_P n_P^{-1} ∫ ‖F_P(λ)‖² dλ`, `n_P = Σ_{P'} |W(𝔞_P, 𝔞_{P'})|`. He defines the Eisenstein
  map on families that are smooth and compactly supported with values in a finite-dimensional
  subspace of `H_P^0`, and extends it to `L̂_𝒫`. The extension uses the density of such
  families, which Arthur does not state separately. Arthur's `H_P^0` (printed p. 34) consists
  of the `K`-finite vectors of `H_P` that lie in a finite sum of irreducible subspaces. In the
  Library's weighted `L²` realization, each component of a family satisfying
  `IsSmoothCompactFamily` takes values almost everywhere in the span of the restriction classes
  of finitely many forms satisfying `IsSquareIntegrableInducedForm`. Their automorphy
  (`IsAutomorphicFunctionOn`) includes finiteness under the archimedean part of `K`, invariance
  under an open subgroup of the finite adelic points and finiteness under the centre of the
  enveloping algebra.
* P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
  109107, §6, condition (6.2) and Lemma 6.2 with its proof, pp. 21–22. The proof of the lemma
  defines `F_Q(λ) = Σ_{s ∈ W(P|Q)} M(s, s^{-1}λ) ψ(s^{-1}λ)` and uses the product formula for
  intertwining operators to show that the family satisfies (6.2). The bridge adapts this
  symmetrization to one-component generators. Delorme's lemma puts a wave packet in the image of
  the Eisenstein map; it is not itself a density or orthogonal-projection statement. The Lean
  proof shows density through the inner-product identity above and constructs no orthogonal
  projection onto `L̂`.
