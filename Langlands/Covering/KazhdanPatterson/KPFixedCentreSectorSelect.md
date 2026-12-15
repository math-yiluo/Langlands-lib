# Selecting outside conditions in a central sector

`IsKPSectorSelector` asks for a bounded local word system and a parameter map such that, on genuine discrete summands in the given central sector with lifted support, equality to a particular parameter detects a prescribed condition. This lets the condition be stated independently of the parameter map.

`HasKPSectorWordTraces.select` uses one such system at each finite place outside the specified finite set. The parameters to detect are those of a given linear class. The conclusion sums the scaled reference weights on a chosen subfamily, inserting the indicator of all the outside conditions, and gives the linear coefficient. The subfamily must contain all summands with nonzero weight satisfying those conditions.

First use `HasKPSectorWordTraces.fiber` for the parameter maps. Nonzero weights force lifted support, using the local data of the empty word. On these summands `kpTraceSatakeFamily.fiber_iff` and the detection hypotheses identify membership in the fibre with the conjunction of outside conditions. `sum_indicator` expresses a sum on a subtype by an indicator on the whole sector, ignoring discrepancies at zero terms. Finally `kpSectorSum_restrict` discards the terms outside the chosen subfamily.

`KPTraceCoverData.tameSelector` supplies this local detection for the finite-place lift condition under the standard generation and spherical target hypotheses. It combines `tameWordSystem` with `globalLift_iff_tameTarget`.
