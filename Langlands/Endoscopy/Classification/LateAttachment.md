# Tame auxiliary families in a packet table

`LateAttachmentStatement` transfers two tests on the generic families of
`LateFamilies` to the occurrences in `AuxiliaryPlace`. These tests arise in
the use of tame summands in Arthur, *The Endoscopic Classification of
Representations*, Proposition 7.2.1(iii)(a), pp. 397–399, and Mok,
*Endoscopic classification of representations of quasi-split unitary
groups*, Proposition 8.3.1(ii)(b), pp. 237–238. The isolation test is a
sufficient condition used in `LateAssembly` for prescribing characters.

`Late.attach` tensors an L-class with the irreducible Arthur factor of a
given positive length, keeping track of the product dimension.
An `AuxiliaryPlace.Attachment` identifies table occurrences bijectively
with the slots of one generic family. Its injective map on parents must
respect the given localization. It requires the generic ranks to be at
most one for unitary groups and at most two otherwise. At each occurrence
the table's full standard label must be the attached generic label, using
the Arthur length in the table.

Under that matching, distinct labels within each generic parent imply
`TameAt` on the same wild subgroup. Each parent with an isolated generic
slot also has an isolated table occurrence. Indeed equality of the table
blocks forces equality of Arthur lengths and of the full labels.
Restriction to the identity in the Arthur factor gives an intertwiner
between repeated copies of the generic representations. A nonzero matrix
block of this intertwiner is invertible by irreducibility and equality of
ranks. Thus generic labels coincide, and the separation tests apply.

The matching and the auxiliary place, including its full localization,
are inputs. The implication does not construct a table, identify the
wild subgroup arithmetically or prescribe the packet pairings.
