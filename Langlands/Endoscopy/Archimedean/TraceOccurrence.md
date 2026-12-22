# Detecting compact types in a twisted trace

The trace and height twist here are those of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2,
pp. 427–428. `CompactTransfer.TraceOccurrenceStatement` isolates the
occurrence argument for the forward support bound of IV.3.4 (1), p. 461,
at the level of inducing blocks. Compare also Delorme–Mezo, *A twisted
invariant Paley–Wiener theorem for real reductive groups*, §7,
pp. 365–367, on compact types and the support of traces.

`Tests.smooth` constructs the space of tests smooth and compactly
supported in the group charts of a topological twisted space with
a point. The group is a linear real reductive group and the compact
subgroup is the fixed subgroup of its Cartan involution.
`RealReductiveGroup.isMaximalCompact` supplies maximality. The chart
at the chosen point gives continuity of all these functions.

The assertions apply more generally to `Tests`. Fix a base point, a
left invariant Borel measure on the group, and a twisting character.
`Occurs` means the existence of an injective intertwiner from a compact
type. The statement gives the following results.

* The group part of a continuous additive height is zero on the
  maximal compact.
* Suppose the left translates of a test have types in `Ω`. If the
  integrated twisted operator has a nonzero trace in the sense of
  `OmegaRepresentation.HasTrace`, at least one of these types occurs
  in the ordinary Hilbert action restricted to the compact subgroup.
* Give each inducing label a fixed compact representation `CompactModel`.
  Assume each coordinate functional lies in the span of traces
  `IsTraceOf` attached to its label. These are traces of arbitrary
  complex height twists of representations whose ordinary compact
  actions embed in that model. If each compact type occurs in only
  finitely many models, the exact sets of such labels give the detection
  property of `Interpolation`. Every finite left type bound then gives
  a uniform finite bound on the inducing support.

The individual trace assertion assumes existence of the trace and
requires no irreducibility of the Hilbert representation. For the
family conclusion the trace expansion, compact model embeddings and
finite occurrence in the models are separate hypotheses. Passing from
inducing support to elliptic coordinates requires a further comparison.
