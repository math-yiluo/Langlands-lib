# Recovering the simple rays from the coroot lines

C. Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Definition 17.1 and Lemma 17.18, compares rational
root data by their lines and integral coroot lattices by indices. This
module derives a way to match simple coroots in subsystems where only the
full sets of coroot lines have been identified.

`SimpleRays p L v` describes an independent family of vectors, positive
for a rational form `p`, on a set `L` of rational lines. It requires the
following property of every linear form nonnegative on the family. The
form is nonnegative on all the `p`-positive rays in `L`, and any subspace
containing its zeros in the family contains all its zeros on these rays.

`CorootChamber.simpleRays` proves the property for the images of the
simple coroots under a rational linear equivalence when they are positive
for `p`. Up to sign, each coroot belongs to the additive monoid generated
by simple coroots. In such a sum the vanishing of the form forces its
vanishing on each summand. The conclusion passes to a positive multiple,
which realizes any `p`-positive representative on that line.

`SimpleRays.matching` matches two such families for the same `p` and `L`.
Give a chosen vector value zero and all the others value one, extending
linearly to the ambient space. The form is nonnegative on the second
family and can vanish there only on the chosen line. If it has no zero
there, the test for the second family with the zero subspace forces the
chosen vector to vanish. Thus each simple line of the first family occurs
in the second. Symmetry and independence give a bijection, and positivity
for `p` gives positive scaling factors.
