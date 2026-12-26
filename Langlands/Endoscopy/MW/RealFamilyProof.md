# Normalizing the representative of the neutral class

`realFamily` proves the [existence criterion](RealFamily.md). The argument follows the choice of representatives in Mœglin and Waldspurger I.1.11, p. 17 with trivial twisting action and then passes to the desired twist by restriction.

Given an ordinary family containing $A$, choose a frame and apply `ofOrdinary` and `KSpace.indexEquiv` from the [ordinary comparison](KSpaceProof.md). This identifies the quotient for $A$ with the finite index set. This direction uses no assumption on constructing new forms.

For the converse take the quotient itself as index set. At its neutral element choose the constant cocycle $1$ and the identity chart on $A$. At any other element choose a representative and apply the pure chart existence hypothesis. For a cocycle $c$, equality of its projected class to a given index is equivalent by the quotient relation to `Frame.SameImage` with the chosen representative at that index. Thus the representatives meet the enumeration hypothesis of [pureFrame](PureFrameProof.md). Give the resulting frame its full inner class. The frame is equivalent to itself via the constant unit cochains, and `isK_of_member` extends the K-condition to the entire class. The normalized choice retains $A$ itself at the distinguished index.

Finally `simplyConnectedDerivedCoverExistence` supplies the derived inclusion and cover for any connected reductive real group. Component existence applied to this choice gives the ordinary family. The [restriction theorem](KSpaceRestrictionProof.md) now gives the twisted space with the prescribed twist.
