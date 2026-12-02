# Two-place reduction to a finite-order central character

`HasTwoPlaceCharacterIdentity` is the conclusion of `DivisionTwoPlaceIdentityStatement` at
fixed local data and a fixed division representation. The proof of
`divisionTwoPlaceIdentity_of_finiteOrder` uses this conclusion to pass from the higher-degree,
finite-order case to the full statement, keeping the field and representation universes free.

Degree one uses the direct scalar-character transfer at the given place. The auxiliary
field and division algebra are both `ℚ₂`. The auxiliary representations on the split and
division groups are trivial. The two index types are singletons with multiplicity one, so the
first-place character identity is the required product identity.

In higher degree the original scalar character has open kernel by smoothness and the central
action on a nonzero vector. A unitary unramified twist makes the scalar character finite-order,
using the reduced norm on the division group. This supplies the kind of local central character
that can be prescribed by the finite-order character extension theorem in Artin–Tate,
*Class Field Theory*, Chapter X, §2, Theorem 5. The resulting two-place identity for the twisted
representation is then untwisted. On matching elements determinant equals reduced norm, so the
inverse twists on the split and division sides multiply the whole identity by the same scalar.
The first-place split representation remains square-integrable and the first-place division
family remains pairwise inequivalent. The distinguished first-place term is equivalent to the
original representation by cancellation of inverse twists. This is the local normalization and
untwisting used in the two-place route of Deligne–Kazhdan–Vignéras, *Représentations des algèbres
centrales simples p-adiques*, §B.1 (printed pp. 78–82).
