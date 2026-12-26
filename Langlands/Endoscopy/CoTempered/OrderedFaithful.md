# Ordered comparisons using the faithful rational action

`OrderedFaithfulStatement` is an internal refinement of the reductions in
`OrderedConnected`, `OrderedAnalysis` and `OrderedBounded` for the application of
the scalar identity in AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, §6.5. The three conclusions use the same packet
spaces, operators and assignments as those reductions.

* `OrderedFaithful.Connected` takes the ordinary induction result and a rational
  realization with its specified dual. Given residual label matching, the
  normalization on the original side in the one-block case and
  `OrderedConnected.Comparisons`, it gives `MatchedInductions`.
* `OrderedFaithful.Analysis` uses `Lemmas` for the transfer, normalization,
  Levi, terminal, image, descent and ordinary induction results. It gives
  `OrderedSwap.ChartAnalysisData` on the same local system from the packet
  and tempered hypotheses, trivial endpoint, even action, assignment and
  `OrderedAnalysis.Data`.
* `OrderedFaithful.Bounded` uses `BoundedLemmas`, adding the results on cuts,
  transfer, bounded families, exchange, fibers and comparison. With packet
  pairings, the row models, common twist, Weil choices, the hypotheses on the
  local system and `OrderedBounded.Data` specified in the declaration, it gives
  `OrderedSwap.ChartData` for the restriction to the degree bound. Its
  `Classification.OrderedConnectedStatement` concerns the packet operator on
  connected groups and is distinct from the matched-induction assertion.

Each occurrence of the natural comparison with opposite induction uses
`rationalAubertOppositeInduction`, proved via the Jacquet comparison. The
ordinary reflection argument requires faithfulness on finite-length objects,
which follows from transported exactness and irreducibility in
`RationalAubertActionExact`. No hypothesis identifies the square of the rational
Aubert functor with the identity. The analytic inputs, including regularity for
the reflection, remain explicit.
