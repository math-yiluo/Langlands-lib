# Exhaustion from a joint Hecke trace comparison

`heckeDetection` proves `HeckeDetectionStatement`. That statement is an
implication whose hypotheses include `GroupedDetectionStatement`,
`OrdinaryDetectionStatement`, `HeckePartitionStatement`,
`HeckeDiscreteStatement` and `HeckeLevelsStatement`; the proof applies
these hypotheses and uses no proof of any of them. It specializes the
hypothesis `OrdinaryDetectionStatement` to the family of all pairs of
radius and image class. The indices within a pair are the actual level
labels in its `fibre`. The common sum for a test and a pair is the trace
on the global discrete subspace belonging to that pair.

For an isotypic part $E$, the `Selections` part of the conclusion of
`HeckePartitionStatement` gives a set $S$ of finite places with a nonzero
outside fixed vector. Its `Partition` part places $E$ in a global fibre
$(t,c)$. If $S\subseteq V_j$, the outside subgroup at $V_j$ is contained
in the one at $S$. At a new excluded place its component is the identity,
which belongs to the old compact subgroup. Consequently the fixed subspace
for $S$ lies in the one for $V_j$. The latter cannot be zero. The cover
property of $(t,c)$ gives a label in that fibre selecting $E$ at $V_j$.
This proves eventual coverage in the form required by ordinary detection.

For each fibre the global trace class hypothesis and the same cover
property give a linear trace form by `HeckeDiscreteStatement` applied
to `HeckeLevelsStatement`. Its `AtLevels` characterization gives the
sum of the ordinary operator traces over the fibre. Rewriting the value
of the form by `IsTrace` yields exactly the common sum. The second sum,
for the further compressions to the prescribed subspaces, is given in
the hypotheses. Applying `OrdinaryDetectionStatement` with
`GroupedDetectionStatement`, the approximation hypothesis and the positive
factorizations finishes the closed span equality. Uniqueness of the
linear form is not needed.
