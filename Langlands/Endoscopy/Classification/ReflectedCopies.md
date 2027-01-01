# Reflection of copies and extension rows

`SimpleLifts.CopyFamily` records a finite family of connected tuples, each
with a natural weight and an auxiliary label. For a choice of reflected
places `R`, the full rows form the dependent sum of the `R.Row` types over
the family. A row retains its family index, even if other indices give the
same labels. A tuple that has no joint extension contributes no rows.

The relation `fibre` fixes the index and all the supplementary full labels.
In a fibre, the distinguished full label determines a row by `ext`.
Conversely, `complete` uses `LocalGroup.Above.transport` to replace this
label by any full label with equivalent restriction. Both assertions hold
independently of the weight and of membership in a supplementary packet.

`Flip` is an assumption on the family of connected tuples. Its involution
preserves the weight, auxiliary label, and all connected labels except at
one specified supplementary place. At that place it transports the model
to the conjugate by a reflection. The lemma `Flip.mem` uses
`LocalGroup.Above.reflect` there and equality elsewhere to retain every
full label. This gives a map on rows whose square is the identity by `ext`.
For `Flip.outerRows` the connected member in each restriction is the model
chosen by `LocalGroup.Above.member`, so its required transport is exactly
the conjugacy supplied by `Flip`. This construction does not assert that
such a permutation of connected copies exists or that it acts freely.
