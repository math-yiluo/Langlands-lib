# Choosing one Weil model per label

The inducing parameter in §§7.3–7.5 of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, can contain different Arthur strings built from
the same Weil representation. This construction supplies the family of
first factors in `StarShapeStatement` from `StarCaseRealization`.

`ModelsWeil b ρ` requires trivial Deligne action, irreducibility on the
norm graph and the singleton multiset of Weil constituents $\{b\}$.
The singleton forces continuity of the graph representation by the
definition of `matrixConstituents`. Its irreducibility then identifies
its class with $b$. An equivalence with a representative of $b$ preserves
traces. Trivial Deligne action makes the trace at any $(w,d)$ equal to
that on the norm graph at $w$. Thus `ModelsWeil.trace_block` applies to
any block of that class with trivial Deligne action, independently of its
Arthur length.

For a realization `U`, `U.weilFamily` chooses the first factor of one
occurrence of each used label and transports it to the dimension recorded
in the label data. `WeilFamily.agrees` compares the result with **every**
occurrence, including repetitions. The family is total on the label type.
An unused label gets the trivial action in the specified dimension, which
may be zero. Only used labels have the irreducibility and class guarantee.

`exists_weil` packages exactly the Deligne and trace conditions for
`starShape`. Given `B.Presents p.residual`, `WeilFamily.shape` applies
`starShape` with `directSumL` to obtain the full multiset of descending
twists `initialStrings X.φ₀` for the associated L-parameter. This uses
the given good-parity realization of the inducing data.
