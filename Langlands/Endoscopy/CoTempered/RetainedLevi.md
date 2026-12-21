# Restoring a GL block at a prescribed residual key

In the inductive cases of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, §§7.4–7.5, one changes the residual parameter and forms the
maximal induction with the original GL factor. This is the construction
on standard parameters and occurrence indices, before any identification
of packet members or induced representations.

`Restores B z y b` specifies the enlarged index and the addition of two
copies of the same block to the multiset at `z`. `residual` computes the
rank change from the enlarged group to the residual group. `change`
shows that retaining the single GL block transfers a rank change of
residual groups to the same change of ambient degrees and families.

`of_range` uses `StandardRange` for the original ambient key. The
residual determinant comparison is an explicit hypothesis for the
ordinary groups. Write the new residual multiset as its good family
plus the remaining summands and their conjugate duals. Adjoin the marked
block to the latter list before applying the range criterion. Its
self-duality gives two equal copies. The determinant equations for pairs
cancel this addition at both ranks, and the two rank changes transport
good type. This argument allows a residual parameter with paired summands.

`presentation` applies whenever the enlarged key has the prescribed
multiset, the two ranks give the same type test, the marked block is
self-dual and the split orthogonal boundary condition holds. Filtering
the multiset identity selects all good occurrences. A good marked block
contributes two more, indexed by a Boolean, and a block of the other
type contributes none. Equality of these enumerated multisets gives an
equivalence of the full index sets preserving each block label. This
also works when the marked block occurs in the residual parameter.
The resulting presentation has residual key exactly `z`.
