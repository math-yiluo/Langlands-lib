# The scalar induction at the mixed packet

`MixedCaseStatement` gives the conclusion `StarPacketMixed R c.X` of the
case (4c) branch of the packet induction, conditional on explicit data at
the smaller group. Its source is AGIKMS, Lemma 7.2.3 and §7.6, especially
Lemmas 7.6.1–2 and the calculation on p. 137.

The larger packet, its chosen occurrence and its Weil block labels come
from `c`. The chain `C` satisfies `CaseC`. The presentation `p` carries
the smaller unhatted packet. The marked occurrence `j` fixes the inducing
member and the ambient summand of the smaller diagram through `StarAt`.
`q` is the dual presentation and `h` is the inner tempered induction.
The mixed action data use exactly the replacement of the given chain.
The GL block is unchanged and its type is tested in the same way on both
groups. The tempered residual member and its marked generator agree.

For a GL block of the same type, `MixedCase.Same` supplies a hatted split
and normalized operators at the two arguments of the cross ratio in
`MixedGamma.Expansion`. The inverse Aubert comparison is required only
at the chosen ambient label. The map `labels` interprets occurrences of
the inner induction in the derivative system. It preserves generator
values at the projected component. Any inner occurrence whose head is
the chosen dual has the prescribed tempered label. `MixedShift.Data`
includes the Jacquet conditions for that label.

The implication uses the action and transfer data, the parameter
expansions, the smaller diagram and its specialization as hypotheses.
It gives a smaller instance with strictly lower inducing degree and the
implication from its scalar equation to the original one. It does not
require a co-tempered hypothesis on the smaller mixed packet.
