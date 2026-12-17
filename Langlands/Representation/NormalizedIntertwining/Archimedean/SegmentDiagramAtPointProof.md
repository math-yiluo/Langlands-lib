# The archimedean segment diagram at a point

The theorem `segmentDiagramAtPoint : SegmentDiagramAtPointStatement` proves
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.11, Proposition (ii),
printed pp. 641–643, for `GL_N(ℝ)` and `GL_N(ℂ)`. The statement is in
`Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramInputs`.
Under conditions (a), (b) and (c) at the point `s`, it asserts three things:

- every value of `N(ww', π', λ'(·))` at `s` has the same image as every value of
  `N(w, w'π', w'λ'(·))` at `s`;
- `N(σw, w'π', w'λ'(·))` is holomorphic at `s`;
- for every compact-chart realization `E` of `I(J, t)`, the family `N_σ` is holomorphic
  at `s`.

## Proof

The proof is one application of the reduction
`segmentDiagramAtPointReduction : SegmentDiagramAtPointReductionStatement`, from the module
`SegmentDiagramAtPointReductionProof`. It is applied to five theorems, each taken from its own
module:

| Input of the reduction | Theorem | Module | Source |
| --- | --- | --- | --- |
| `UnitaryHolomorphyStatement` | `unitaryHolomorphy` | `UnitaryHolomorphyProof` | MW Proposition I.10, p. 639 |
| `RestrictedCocycleStatement` | `restrictedCocycle` | `RestrictedCocycleProof` | MW §I.1 (1), restricted along a parameter map |
| `SegmentRealizationStatement` | `segmentRealization` | `SegmentRealizationProof` | MW §I.8, p. 633; §I.11, p. 640 |
| `SegmentImageAtPointStatement` | `segmentImageAtPoint` | `SegmentImageAtPointProof` | MW §I.11 (ii), pp. 641–643 |
| `SegmentQuotientHolomorphyStatement` | `segmentQuotientHolomorphy` | `SegmentQuotientHolomorphyProof` | MW §I.8, p. 634; §I.11 (ii) |

All of these modules are in `Langlands/Representation/NormalizedIntertwining/Archimedean/`.

The reduction follows MW's argument. Proposition I.10 applies to the blocks `π'` at
`λ'(s)`, because condition (a) is exactly its hypothesis. It gives presentations of the
normalized operators that are regular at `s`, restricted along the affine map `λ'`. The
cocycle relation then shows that the image of `N(w, w'π', w'λ'(s))` contains the image of
`N(ww', π', λ'(s))`. The reverse inclusion is `segmentImageAtPoint`. The realization makes
`N(w, w'π', w'λ'(·))` holomorphic everywhere. With that inclusion and conditions (b) and (c),
`segmentQuotientHolomorphy` gives the holomorphy of `N(σw, w'π', w'λ'(·))` and of `N_σ` at `s`.
