# Proof of the auxiliary comparison at a lift

`auxiliaryArcImage` combines the geometric comparison with the component
sequences of the two root groups. This realizes the map of coinvariants
in the auxiliary construction of Ngô, §3.9, pp. 51–52.

The proof first extracts a component quotient over a specified intermediate
field. Evaluation of the generic branch on a tensor with first factor one
is the normalized branch value. Thus the lift computed by the quotient is
the prescribed point. `cameralComponentQuotient` supplies the loop quotient
from the normalized sequence. On the original side its dual version also
identifies the kernel, and the normalized result gives generic connectedness.

`auxiliaryCameralCover` transports good characteristic and the discriminant.
The open root model exists by `cameralRootOpen`, and `cameralComponents`
applies to its pullback. `auxiliaryLoopEvaluation` supplies the group maps
before any lift is chosen.

For a chosen lift, auxiliary monodromy is the original monodromy followed
by the Weyl isomorphism. Injectivity gives equality of kernels and hence of
fixed fields. After rewriting the auxiliary quotient over this same field,
the two branch formulas imply compatibility on every toral function by
injectivity of the inclusion in the geometric closure. The loop comparison
therefore acts by character restriction. Finally `cameralSplitting` supplies
a tame generator, and `auxiliaryPicardComparison` gives the bijectivity,
topological embedding and component image assertions.
