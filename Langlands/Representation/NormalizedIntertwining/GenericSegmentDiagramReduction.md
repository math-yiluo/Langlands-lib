# Inputs for the generic segment diagram

The module `Langlands.Representation.NormalizedIntertwining.GenericSegmentDiagramReduction`
reduces `GenericSegmentDiagramStatement` (module `SegmentDiagram`) to information about the
full normalized operators and the reversal at the parameter of the diagram. The analytic
argument is `segmentDiagram_of_reversalFactorization` (module `SegmentDiagramDescent`); this
module states its inputs and rewrites its conclusion in the coordinates of
`GenericSegmentDiagramStatement`.

## The inputs

`HasSegmentDiagramInputs ψ ν π J w' w σ θ μ s` concerns the six restricted normalized
families of `segmentDiagram_of_reversalFactorization` along the parameter map `θ`:
`H₁ = N(w', π, ·)`, `H₃ = N(ww', π, ·)` and `H₅ = N(σww', π, ·)` along `θ`;
`H₂ = N(w, w'π, ·)` and `H₄ = N(σw, w'π, ·)` along `w'θ`; and `H₆ = N(σ, (ww')π, ·)` along
`ww'θ`. The families `H₂`, `H₄` and `H₆` are typed with the targets `(ww')π` and `(σww')π`.
It states:

- `H₁`, `H₂`, `H₃` and `H₅` are holomorphic at `s`;
- `H₄` has a nonzero value at `s`;
- `H₆` has a presentation; its full operator may have a pole at the parameter;
- every value of `H₂` at `s` and every value of `H₃` at `s` have the same image;
- there are maps `D(t) : I(w'π, w'θ(t)) → I(J, μ(t))`, surjective, and
  `E(t) : I(J, μ(t)) → I((ww')π, ww'θ(t))`, injective, each given by one linear map on the
  compact charts for all `t`, such that every regular value at `t` of every presentation of
  `H₂` equals `E(t) ∘ D(t)`.

`segmentDiagram_of_inputs`: under `NormalizedCocycleStatement`, for irreducible admissible
blocks, these inputs give the conclusions of `segmentDiagram_of_reversalFactorization`. They
are rewritten for the successive permutations of `GenericSegmentDiagramStatement` (the blocks
`w'π`, then `w(w'π)`, …), and equalities of operators become equalities of their
evaluations `inducedEval` at every group element.

## The statement for the segment list

`GenericSegmentDiagramInputsStatement` takes the hypotheses of the Proposition of Mœglin and
Waldspurger, *Le spectre résiduel de GL(n)* (Ann. Sci. ÉNS 22, 1989), §I.11, printed p. 640,
in the form of `GenericSegmentDiagramStatement`. The hypotheses are:

- generic unitarizable representations `π_i` of `GL_{n_i + 1}(F)`;
- a real `ε ≤ 1`;
- for each `i` a presentation `π_i ≅ δ_{i,1}[v_{i,1}] × ⋯` with irreducible, unitarizable,
  square-integrable `δ_{i,l}`, `|v_{i,l}| < 1/2` and `ε ≤ 1 - 2|v_{i,l}|`;
- blocks `J_i`, each isomorphic to the image of a value of
  `N(Fin.revPerm, (π_i, …, π_i), (k_i/2, k_i/2 - 1, …, -k_i/2))`;
- permutations `σ`, `w'` and a parameter `s` satisfying conditions (a), (b) and (c) of the
  Proposition. Condition (a) is `-ε < Re(λ'(s)_{j₁} - λ'(s)_{j₂})` for `j₁ < j₂`, where
  `λ'(s) = w'⁻¹ λ(s)`. Condition (b) says that `σ` is increasing on each segment. Condition (c)
  is `-ε < Re(s_i - s_j)` for `i < j`.

It concludes `HasSegmentDiagramInputs` for `π' = w'⁻¹(π_1, …, π_1, …, π_m, …, π_m)` with
`k_i + 1` copies of `π_i`, the blocks `J`, `w'`, the segment reversal `w = segmentReversal k`,
`σ`, the parameter map `θ = λ'` and `μ` the identity, at `s`.

`genericSegmentDiagram_of_inputs`: `NormalizedCocycleStatement` and
`GenericSegmentDiagramInputsStatement` imply `GenericSegmentDiagramStatement`. The generic
blocks are irreducible and admissible, so `segmentDiagram_of_inputs` applies.
