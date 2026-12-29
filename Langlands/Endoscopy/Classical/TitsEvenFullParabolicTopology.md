# Topology of the standard parabolics of `O_{2m+2}`

The module `Langlands.Endoscopy.Classical.TitsEvenFullParabolicTopology` proves two
topological facts about the standard parabolics `fullParabolic hf F s` of the full orthogonal
group `ClassicalTits.Even.fullPoints m d` over a p-adic field `F`. Here `hf` is a proof of
`FullParabolicStatement` and `s` is a standard flag.

## Statements

- `isClosed_fullP F s`: the subgroup `fullP s` is closed in `fullPoints m d`.
- `continuous_fullParabolic_projection F hf s`: the Levi projection
  `(fullParabolic hf F s).split.projection : fullP s → fullM s` is continuous.

## Proofs

By definition, `fullP s`, `fullM s` and `fullN s` are the preimages in `fullPoints m d` of the
conjugates, by the change of basis `basis (stableFlag s)`, of the block parabolic, block Levi
and block unipotent subgroups of `GL_{2m+2}(F)` for the label shape of `stableFlag s`.

- **Closedness.** The block parabolic is closed (`BlockShape.isClosed_parabolic`). Conjugation
  preserves closed subgroups (`Aubert.General.isClosed_conjugateSubgroup`), and the inclusion
  of `fullPoints m d` is continuous. So the preimage `fullP s` is closed.
- **Continuity of the projection.** The library proves `fullParabolicStatement` by restricting
  the conjugated block decomposition to `fullPoints m d`
  (`GenericIntertwining.CellCriteria.semidirect_comap`). The restriction uses that the full
  group is factor closed for the block Levi and unipotent subgroups
  (`fullIsFormGroup … |>.factorClosed_levi`, transported by `factorClosed_conj`). A
  semidirect decomposition is a proposition, so the projection of `fullParabolic hf F s` is
  that of this restriction. By `CellCriteria.continuous_projection_comap`, it is enough that
  the projection of the conjugated block parabolic, read in `GL_{2m+2}(F)`, is continuous. By
  `conjugate_projection_val`, that projection is `x ↦ b · π(b⁻¹ x b) · b⁻¹` with
  `b = basis (stableFlag s)`, where `π` is the block projection. The block projection is the
  continuous Levi projection followed by the continuous Levi embedding
  (`BlockShape.generalSemidirectDecomposition_projection`). The argument is the one the module
  `EvenOrthogonalOpenCellProof` uses for `SO_{2m+2}`
  (`continuous_standardParabolic_projection`), with the full group in place of the special one.
