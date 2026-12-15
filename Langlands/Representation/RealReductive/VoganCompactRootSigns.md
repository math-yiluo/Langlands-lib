# Compact roots and the grading element

`VoganCompactTransfer.grading` places the parabolic grading element in the ambient compact Cartan of an arbitrary transfer. Indeed the common Cartan lies in the Levi, so the grading element centralizes it and belongs to it by self-normalization.

The common Cartan is stable under the conjugate-linear dagger because the Levi Cartan is the complexification of a real compact Cartan and the inclusion preserves dagger. For a nonzero root vector, applying dagger reverses the bracket. Invariance of the trace form and its nonzero pairing of the vector with its dagger then identify the weight of the dagger as the opposite root.

Every compact root has real value on the self-adjoint grading element. A positive grading value gives a vector in the nilradical by the grading eigenspace description. A zero value puts the vector in the Levi. The Levi inclusion commutes with the Cartan involution, so the preimage is compact as well. A negative value for a positive root would put an opposite root vector in the nilradical, contrary to the positivity required by compact transfer.

Thus `positive_roots` supplies the root condition of `isTransfer_of_positive_roots`. The resulting `isTransfer_of_intertwiner` applies to any nonzero determinant-twisted compact intertwiner whose image the compact nilradical annihilates.
