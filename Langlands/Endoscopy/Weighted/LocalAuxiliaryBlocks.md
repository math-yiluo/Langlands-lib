# Standard cancellation with only the auxiliary blocks to choose

This module applies the splitting and cancellation of Halleck-Dubé,
Lemmas 16.14–16.15, pp. 154–155, to the local data of Theorem 16.6,
p. 152. It isolates the block comparisons still needed to obtain
`StandardLocalIdentity`.

The pinning supplies an invariant direction regular on the Levi roots.
`LocalLevi.chamberDirection` pairs the character coordinates with the
principal cocharacter. The Galois action preserves this pairing and
surjects onto the unramified quotient. On each Levi root the pairing
is twice its height, a nonzero **integer**. Combining this direction
with the invariant cut of the given rational parabolic produces
`LocalLevi.leviDirections`.

Fix normalized local data, a chamber for the endoscopic Levi and an
invariant frame. Suppose the prime characteristic divides neither the
ambient Weyl order nor the order of the finite quotient. For an
admitted subsystem in a proper Levi, `LocalData.lowerModel` selects
a normalized family by `nodeModel_nonempty`. At the top the prescribed
families remain in force. `LocalData.Auxiliary` asks for the removed
block of the original system and the removed blocks of the induced
systems, each in its own Levi coordinates. `Auxiliary.blocks` joins
them to the retained families.

`Auxiliary.Compares` requires compatibility of the removed blocks under
strict restrictions, the endoscopic comparisons in all Levis on the
whole and removed sets of places, and a nonzero original unweighted
factor on the removed set. Given `LocalFaceModelStatement`,
`Auxiliary.equation` deduces the local equation by `equation_of_face_model`.
`standard_of_auxiliary` applies this reduction for every integral
regular parameter, allowing the auxiliary blocks to depend on the
parameter. The existence of blocks satisfying `Compares` remains a
hypothesis.
