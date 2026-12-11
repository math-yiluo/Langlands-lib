# Iwasawa coordinates of a specified minimal pair

The split Lie subalgebra and the regular element of a minimal pair specify
Iwasawa coordinates for the same positive system. The split equivalence
identifies the two realizations in the ambient real algebra. The half-sums
agree because both compute half of the trace of the split adjoint operator
on the nilradical. The root comparison transports the eigenvector equation
through the split equivalence.

`traceFormLinearRight` realizes the ordinary trace pairing with the first
argument fixed as a real linear functional. `parameterWeight` takes the
exponential of the sum of the half-sum of roots and this functional on
the Iwasawa projection. The linear forms are continuous in finite
dimension, so the resulting weight is continuous on the group.

The minimal-pair convention is that of Borel–Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, second edition
(2000), IV.1.1, p. 75. Their Iwasawa logarithm in IV.4.8, p. 86, uses the same
split coordinate, since the split subgroup normalizes the unipotent subgroup.
