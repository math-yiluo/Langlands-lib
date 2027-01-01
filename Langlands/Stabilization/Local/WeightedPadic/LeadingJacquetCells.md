# From fixed orbit traces to comparison of the leading restrictions

`LeadingReduction` is the internal implication from three fixed-cell identities
of `GradedMackeyCells` to `LeadingComparison` of `OpposedJacquet`. It applies
in the dimension range where the inducing Levi has dimension at most that of
the restricting Levi. The two restricting charts must have the same Levi source,
embedding and twisting origin.

The hypotheses are the expansion over fixed parabolic double cosets, the
transport formula on a full orbit and the assertion that each remaining orbit
gives zero or a proper induction of a covariant distribution. The conclusion
asks for normalized Jacquet traces of the induced series in the two charts
whose difference belongs to `Graded.lower`.

The motivation is that full transport only uses the Levi embeddings and
origins. One can therefore seek common representatives for the leading cells
and cancel their transported traces before using the proper-orbit assertion.
This file states the implication.
