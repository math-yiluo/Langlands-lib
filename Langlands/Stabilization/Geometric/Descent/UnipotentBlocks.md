# Recognizing unipotent indices in either basis

The full unipotent spaces of Arthur, *A stable trace formula II*, §1,
pp. 16–17, are described in terms of the distribution bases of *A stable
trace formula I*, §§1 and 5. The following comparison reconciles the
transfer support criterion with a test on the semisimple part itself.

## A common central section

Suppose two points in components of a multiple group are geometrically
conjugate through the frames. For each rational point of the common
torus, one of the two points equals its embedding if and only if the
other does. Indeed, use a frame and extend scalars to the algebraic
closure. The compatibility of the torus embeddings identifies the two
images of the central point under the frame isomorphism. Its conjugacy
class is a singleton. The isomorphism is injective and the field
extension is faithfully flat, so equality descends to the original
sections.

For a semisimple orbit over a finite set of places, being an identity
class means that any chosen representative belongs to the image of the
central torus. To see the reverse implication, undo the translation and
conjugation relating this representative to the one defining the orbit.
Conjugation fixes the central point. Absorb it into the central
translation parameter in both directions to identify the orbits. This
works even for the restricted conjugators in the height domain.

## The two bases

Apply the common-section argument at every place to see that the
identity condition is constant on `stablePart`. This uses only geometric
conjugacy for the grouping of coordinates. No identification of geometric
and stable conjugacy for general semisimple classes is needed.
`IsUnipotentPart` tests whether the part contains an identity class.
By `liesOver`, either every invariant index in the part is unipotent or
none is. Accordingly `unipPart` is the full space or zero. Every vector
of the extended basis is nonzero, so membership in `ΔEunipSupport` is
also equivalent to `IsUnipotentPart`. Together with
`mem_ΔEunipSupport_iff` this identifies the test on a part with the test
on the entire transfer row.
