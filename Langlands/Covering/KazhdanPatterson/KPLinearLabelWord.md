# The ordinary labelled word as a trace on the full quotient

For a real label function $d$ on `KPLinearIndex K r`, `kpLinearLabelSpace d t` is the closed sum of the cuspidal realization closures indexed by $d(S)=t$. This construction realizes the label selection in `kpTraceLinearWordTrace` by a projection on the input of an operator. It works also for an empty label fibre.

All these closures lie in the canonical cuspidal subspace. The orthogonal family in `kpLinearClosure_hilbertSum` shows that each excluded summand is perpendicular to the whole closed sum. Consequently the projection acts by the indicator of $d(S)=t$ on each summand.

Let $B$ preserve the cuspidal subspace and have trace-class compression to that subspace. Then $B$ composed with the label projection factors through this compression, hence is trace class. Its range is cuspidal. Apply `kpTraceLinearWordTrace.eq_of_cuspidal` with constant label, and expand both word traces by `kpTraceLinearWordTrace.eq_tsum`. The projection formula gives equality term by term, even when $B$ moves vectors between summands.

The integrated ordinary test `kpLinearRestrictedAction` preserves the cuspidal subspace by invariance under the right action and closedness under integration. Thus `kpLinearLabelWord` first projects onto the selected closed sum, applies the integrated test, and finally applies `kpTraceAmbientWord`. It is trace class on the full canonical $L^2$ space. By `kpLinearRestrictedWordTrace.eq_label`, its operator trace times `kpLinearNormalization K r` is the ordinary restricted word trace.
