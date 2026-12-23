# Transport to wall crossings with representative one

`CompactLabel.chamber X` uses the parabolic `S.lexChamber X` and the
identity representative. Every label has the same positive directions
as some such label by `exists_chamberLift`. The ratio of two of these
particular lifts also has representative one.

`CompactLabel.induction` proves a property of ordered pairs of labels
from three inputs. The property must hold for pairs with equal positive
directions and for adjacent pairs of the form `chamber X`, `chamber Y`,
and be preserved under length-additive composition. For an arbitrary
adjacent pair, change both labels to ones with representative one. These
changes leave the chambers unchanged, so both compositions are additive.
Then use `RootArrangement.Chamber.gallery` to reach the final chamber by
successively crossing walls that separate it from the first. The induction
maintains the property for a label over each chamber reached. One more
equal-chamber step reaches the desired final label.

`CompactLabel.adjacent_inverse` transfers the inverse identity to arbitrary
adjacent labels for maps between label-dependent spaces. It assumes the
diagonal identity and length-additive composition. In the round trip,
insert the two chosen labels using additivity. Compose away the change
of label at the turning point, cancel the crossing and its reverse for
the chosen pair, and compose the remaining changes of label to obtain
the diagonal identity. This allows the inverse input to be restricted
to pairs having the same split data and identity representative.
