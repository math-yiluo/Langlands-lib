# The mixed sequence attached to a segment

`SegmentRow B` records a segment, a representation realizing its head and an identification of the rank of `B` with the segment degree under which `B` realizes its socle. This packages the two sides of segment duality needed to use the linked segments construction in the setting of AGIKMS, Proposition 4.5.2 and Corollary 4.5.3 (pp. 94–96).

`quotient` chooses a Langlands head for the length-two Speh multisegment by multisegment head existence. The standard module surjects onto it, so `Diagonal.original` supplies `linked`, the sequence with the diagonal induction as kernel. `original` transports it to the specified rank. `standard` records the standard module description of `middle`, and `support` transfers the corresponding support degree to `kernel` by the injection.

Assuming `TerminalProductStatement` and positive base rank, `presented` applies the comparison for the pair at half twists to identify the ordinary terminal object of the middle with `halfPair` and give the return comparison. For a centered segment and a positive-rank residual Langlands head with centered multisegment, `familySequence` adjoins that head on the right and `standardProduct` describes the resulting middle term.

`comparisons` takes an ordinary presented dual for the residual factor and an ordinary terminal identification for the isolated kernel. Under the same product comparison assumption it obtains both directions of duality for the family middle and the forward terminal identification for the family kernel by `familyModels`. Independently, `InputSequence.embedding` gives an injection of the isolated kernel's dual into `halfPair`. No compatibility of this injection with twists is asserted here.
