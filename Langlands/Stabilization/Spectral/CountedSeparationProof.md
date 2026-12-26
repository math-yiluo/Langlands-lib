# Proof of separation from compact-level counts

The theorem `countedSeparation` proves `CountedSeparationStatement`.

## Auxiliary lemma: the coefficient does not depend on the assembly label

The lemma `ProperFamily.coefficient_independent` of
[OrdinarySeparationProof](OrdinarySeparationProof.md) shows, under
`StandardAtZeroStatement`, that for any two labels $s$ and $j$ the coefficient
at $j$ of the ambient family `R.terms h s L V` assembled at $s$ equals the
coefficient at $j$ of the family `R.terms h j L V` assembled at $j$.

By `ProperFamily.terms_standard` the intertwining operators of both families
are standard at zero. The uniqueness clause of `StandardAtZeroStatement`
therefore makes them equal. The two families differ only in their selected
spectral parts and their intertwining operators, and `selected j L V B`
replaces the selected parts by those at $j$. So
`selected j L V B (R.terms h s L V)` equals `R.terms h j L V`. Rewriting both
coefficients with `coefficient_zero` and simplifying with `trace_piDisc` then
gives equal integrands.

## Main proof

Assemble `SliceInputs` using `inducedSlice`, `canonicalSliceTransfer`,
`sliceSeparation`, `sliceTraceClass`, `traceNormBounds`, `restrictedSlice`,
`characterTranslate`, `levelSelectedTranslateEstimate`,
`properRemainderIdentification`, `properCoefficient` and `standardAtZero`.

The outside subgroup is compact because it is the image of the compact level
under the continuous inclusion. Each Hecke label function vanishes off the
away subgroup by `awayHeckeValue`, so `distinctLabels_of_zero_extension`
applies. At every compact open finite test level, apply
`CountedDiscreteSpectrum.rows` to the main spectrum and to every induced
spectrum with these same labels. This proves `HasEllipticSelection` at each
label.

Apply `ellipticSeparation` at the initial label $s$. This gives the standard
operators, integrability, and the absolute sum for `infinitesimalRadius`.
Apply it again at each label $j$ for the separation. By `properFibre` the
proper compressions are trace class. Integrating the proper sum with any
realizing transfers and standard return maps gives exactly the weighted fibre
traces, and in particular this holds for the operators of the family assembled
at $s$. Finally the auxiliary lemma identifies the coefficient of the family
assembled at $s$, evaluated at $j$, with the coefficient of the family
assembled and evaluated at $j$. Substituting the integral identity into the
separation at $j$ finishes the proof.
