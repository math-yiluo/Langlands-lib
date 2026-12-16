# Fine compact types from the unitary principal series

For theta-stable data, `imaginarySeries` is the normalized principal series of
the theta Levi on the original character line, with the parameter replaced
by its imaginary projection. This is the auxiliary unitary representation
used here for the first step of Vogan, *Representations of Real Reductive Lie
Groups* (1981), Proposition 4.4.1, p. 192. The compactness of the minimal
zero Levi makes the character unitary. The unitary decomposition theorem
then gives a finite orthogonal sum of irreducibles.

Suppose that **each** constituent of such a decomposition contains a fine
compact type for the given data. Then `covered_principalFamily` constructs a
principal family in which each inducing summand contains a fine compact
label. The hypothesis on irreducible constituents is separate from this
reduction.

The proof uses the decomposition of the inner series at the stage determined
by the real part of the parameter. For each inducing summand, the exponent
change in `exists_imaginary_piece` gives a nonzero unitary subrepresentation
at the projected parameter whose compact types occur in that summand. The
coefficient isometry identifies the lifted character line with the original
one, giving an isometric embedding into `imaginarySeries`.

The adjoint of this embedding is a surjective intertwiner, so its restriction
to some irreducible constituent is nonzero. The kernel on this constituent
is closed and invariant, hence zero (`IsOrthogonalSumOf.exists_injection`).
The resulting bounded injection gives an injection on Harish-Chandra spaces.
Composing a compact intertwiner with this injection preserves nonvanishing
(`OccursIn.of_hilbert_injection`). Thus a fine type supplied by the
hypothesis occurs in the original inducing summand, where `label_of_piece`
provides the required character condition. Compatibility with direct sums
gives the standard inductions in the family.
