# Lifts for the rank-two Whittaker comparison

The rank-two comparison in Kazhdan and Patterson, *Metaplectic forms*,
§II.3, p. 134, uses the reversing Weyl element, the upper root group and
rational diagonal matrices. This module realizes the lifts of these elements
on `KPRankTwoAdelicCoverData`.

`gaussUnipotentFamily` is the canonical adelic splitting of the block
unipotent groups. The upper transvection \(I+xE_{12}\) is the block unipotent
matrix with \(1\)-by-\(1\) off-diagonal block \(x\). The canonical local
upper lift and the local lift of that block have the same projection, so
uniqueness on the divisible additive parameter identifies them. The
place inclusion then sends this lift into the adelic upper root splitting.

`gaussWeylLift` is the cocycle section of the reversing permutation at each
finite place. At a tame place this lift belongs to the lifted integral level.
At each complex place it is the reversing permutation with trivial central
coordinate in the split cover. The projection agrees with the reversing
permutation over the completion since the entries of its matrix are zero
or one.

`gaussRationalDiagonalComponents` chooses a preimage of a rational
diagonal lift under the surjective map from the restricted product of
local covers to the adelic cover.
