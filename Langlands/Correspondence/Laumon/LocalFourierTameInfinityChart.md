# The local Fourier product over the tame infinity chart

In the proof of Laumon (1987), Proposition (2.5.3.1), printed pp. 165–167,
the local transform at `(∞,∞')` is compared with the kernel on the chart
`𝔸¹_t × T'`, the source chart of `h(t,t′) = (tt′,t′)`. The blow-up center on the target `y`-line is `(y,s′) = (0,s′)`.

`localFourierToTameInfinityChart` is the map `T ×_k T' ⟶ 𝔸¹_{T'}` over the
target trait whose coordinate is the source uniformizer `t`
(`localFourierToTameInfinityChart_comp`).
`endTraitToChart_appTop_lineCoordinate` records that the chart map of an end
trait pulls the coordinate back to the uniformizer. With it,
`localFourierToTameInfinityChart_map` shows that the map is compatible with
the chart map of the source end trait at `∞` and the base change
`𝔸¹_{T'} ⟶ 𝔸¹_k`. `isPullback_localFourierToTameInfinityChart` shows that
the resulting square is cartesian. It pastes the defining square of
`T ×_k T'` with the cartesian square of the affine line under base change.
Since the chart map of the end trait is weakly étale
(`weaklyEtale_endTraitToChart`), so is its base change
(`weaklyEtale_localFourierToTameInfinityChart`).

`localFourierClosedPoint_comp_toTameInfinityChart` computes the image of the
pair of closed points: the residue of the uniformizer is zero, so it is the
point `(t,s') = (0,s')`. `localFourierStrictPoint_comp_toTameInfinityChart`
lifts this to the strict special fibres: the lift of the closed pair maps to
`tameInfinityStrictPoint`.

The coordinate calculation uses `endTraitToChart_appTop_lineCoordinate`. [Pullbacks to the end charts](FourierEndChartPullbacks.md)
