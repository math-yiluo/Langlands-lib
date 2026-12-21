# Normalized induction on `SO_{2m+2}` inside `O_{2m+2}` and on the matrix model

Module: `Langlands.Endoscopy.Classical.TitsEvenSpecialTransport`, namespace
`Langlands.Endoscopy.ClassicalTits.Even`.

## Setting

`F` is a p-adic field, `d ∈ Fˣ`, `fullPoints m d` is the isometry group `O_{2m+2}(F)` and
`special m d` its identity component `SO_{2m+2}(F)`, with the topologies of the scope
`PadicFull` (module `TitsEvenFullTopology`). `points m d` is the matrix model of
quasi-split `SO_{2m+2}` with the topology of the scope `EvenOrthogonal.MatrixModel.PadicPoints`,
and `specialEquiv F m d : special m d ≃ₜ* points m d` is the identity on matrices. For a flag
`s : StandardFlag m d`, `specialParabolic hf s` is the parabolic of `special m d` cut out of
the standard parabolic `fullParabolic hf F s` of `O_{2m+2}`, and
`standardParabolic F (stableFlag s)` is the standard parabolic of the matrix model.

The module `GenericIntertwining.ParabolicTransport` transports normalized parabolic
induction, Weyl lifts, intertwining operators and extended self-maps along an isomorphism of
topological groups `e : H ≃ₜ* G`, given `Parabolic.Transport e D' D`: the parabolic, Levi
and radical of `D'` correspond under `e` to those of `D`. This module supplies that
hypothesis for `e = specialEquiv F m d`. It also states the two results of
`TitsEvenFullTopology` about the two kinds of flags without their hypotheses, using the
Library proofs `fullParabolicStatement`, `epsilon` and `fullComparison`.

## Declarations

- `specialTransport hf s : Parabolic.Transport (specialEquiv F m d) (specialParabolic hf s)
  (standardParabolic F (stableFlag s))`. It is assembled from `mem_specialParabolic_P`,
  `mem_specialParabolic_M` and `mem_specialParabolic_N`.
- `specialTransport_full s`: `specialTransport` for the parabolic built from the proof
  `fullParabolicStatement` (module `TitsEvenFullParabolicProof`).
- `specialInd s π`, for a representation `π` of the Levi of
  `standardParabolic F (stableFlag s)`: the equivalence `Parabolic.Transport.ind` of
  `specialTransport_full s`. It identifies the restriction along `specialEquiv` of the
  normalized induction of `π` on `points m d` with the normalized induction on `special m d`
  from `specialParabolic fullParabolicStatement s` of `π` composed with the Levi isomorphism.
  `specialInd_eval`: the image of a section `f` takes the value `f (specialEquiv x)` at
  `x` (by `rfl`).
- `exists_reflection_full`: there is `ε ∈ O_{2m+2}(F)` that is a `Component.Reflection` for
  `special m d` (`ε² = 1`, and `ε` maps the nontrivial coset of `SO_{2m+2}(F)` into
  `special m d`) and lies in `fullM s` for
  every flag `s` with no wing or with a wing after the last cut `m`. This is
  `exists_reflection` applied to `epsilon` (module `TitsEvenEpsilonProof`).
- `fullP_le_special_full s hw hl`: for a flag `s` with a wing (`s.wing ≠ none`) and
  `s.cuts.last ≠ m`, `fullP s ≤ special m d`. This is `fullP_le_special` applied to
  `fullComparison` (module `TitsEvenFullComparisonProof`).

## Mathematical content

A standard parabolic of `O_{2m+2}` either meets both components or lies in `SO_{2m+2}`
(AGIKMS Remark D.2.2). For the first kind, `exists_reflection_full` gives an element of
the Levi exchanging the two components. For the second kind, `fullP_le_special_full` gives
the containment `P ≤ SO_{2m+2}` required by `Component.zeroExtension` and
`Tempered.ZeroExtensionCompatibilityStatement`. In both cases,
`specialTransport` identifies the parabolic of `SO_{2m+2}` with a standard parabolic of the
matrix model. Through `ParabolicTransport`, results stated for the matrix model therefore
apply to induction on `SO_{2m+2}` inside `O_{2m+2}`. The transport concerns only the
parabolic, Levi and radical subgroups, and it holds for every `m`. The extension of Levi
subgroups by Weyl elements is a separate question: in split dimension four,
`ClassicalTits.Four.obstruction` (module `TitsObstructionProof`) treats it.

## Provenance

Derived. The source context is AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv 2410.13504v3), Remark D.2.2, for the passage from
`G = O_{2n}` to `G° = SO_{2n}`; normalized induction follows §1.7. The module only combines
`TitsEvenFullTopology`, `ParabolicTransport` and the proofs `fullParabolicStatement`,
`epsilon` and `fullComparison`.
