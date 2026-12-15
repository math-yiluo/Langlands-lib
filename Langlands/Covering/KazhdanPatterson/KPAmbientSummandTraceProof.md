# Trace of an ambient product on a single summand

`kpAmbientSummandTrace` proves `KPAmbientSummandTraceStatement`. Apply `kpPositiveSummandTrace` to get continuous actions on the summand $X$ and the occurrence $W$. Write $N=L^*L$ and $Q=Y^*Y$ for the two positive tests. The criterion gives commutation of $N$ with the finite action, its restriction to $Q$ and a sufficient condition for $Q$ to be trace class.

Use `kpSummandProductTraceData` to obtain the nonzero outside level projection $P$, the separation property of the specified local models, the commutations between places and with $P$, and the product trace formula conditional on trace class of $Q$. The pure archimedean action commutes with the finite action by disjoint support. Thus `kpFiniteTestRestriction` gives

$$
j^*T(f)j=M(f)NP,
$$

where $M(f)$ is the product of the modeled local tests. The same restriction theorem uses the ambient trace-class bounds for all tuples to produce a nonzero operator $Z$ commuting with the archimedean action for which $ZN$ is trace class. This meets the criterion for $Q$. Applying the conditional product formula to the displayed equality yields the asserted trace.
