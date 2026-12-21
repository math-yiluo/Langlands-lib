# Proof of the even-length row reduction

`MainDiagram.evenRow` proves `EvenRowStatement`. For even $b$, the
tempered member of the selected standard module is $\tau_0$ by
`R.tempered`. The witness for `OriginalTemperedRow` gives the same
group and class. Injectivity of the dependent pair constructor
identifies the two classes on the residual group. Composing the
realization of the second row with `R.equiv.symm` gives an equivalence
$E$ from that row to the selected standard module.

The composite $E\circ M.\mathrm{into}$ is an injective endomorphism.
The multiplicity witness supplies a finite composition series, so
`LengthCriterionProof.isFiniteLength_of_hasCompositionSeriesLength`
gives finite length over the complex group algebra. In particular the
module is Artinian. Passing to the corresponding group-algebra linear
map, `IsArtinian.surjective_of_injective_endomorphism` proves that the
composite is onto. Injectivity of $E$ gives surjectivity of `M.into`.
This argument allows the selected inclusion to differ from $E^{-1}$.

By the definition of `HalfSegment.kappaTwice`, even $b$ gives
$2\kappa=1$. Each segment of $\mathfrak m_{\rm GL}$ has doubled
midpoint $b-1-2j$, an odd integer and hence nonzero.

The last part uses `M.Specialization`. Lifting an arbitrary vector
through `M.into` gives the identity action on the whole row. The same
surjectivity identifies the range of `M.vertical` with the range of
its composite with `M.into`, which is the range of `D.incl`. Each
direction of the scalar equivalence now follows by taking a preimage
in the other presentation of this range.
