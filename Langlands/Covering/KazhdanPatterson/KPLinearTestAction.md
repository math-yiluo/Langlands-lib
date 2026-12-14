# Canonical linear test operators for the spherical expansion

`kpLinearTestAction` integrates the right regular action on the canonical positive-centre quotient against a compactly supported continuous test on the norm-one group, with its Haar measure. Continuity of orbit maps and second countability of the acting group give strong measurability. The action is isometric.

Compression to the full cuspidal subspace gives the canonical norm-one cuspidal integrated action by `IsotypicTrace.compression_integratedIsometricAction`. For a positive-quotient test in the given split presentation, the canonical cuspidal trace-class theorem therefore applies to this compression. The analogous identity `kpLinearCompression_test` on each split-centre-trivial realization identifies its compression with `kpLinearRealizationTest`, the integral of the restricted action.

The image of a spherical subgroup under local insertion is compact by continuity, hence belongs to the kernel of every adelic character norm. This supplies elements of the norm-one group without choosing a splitting. If the test is left invariant by these insertions outside $V$, `integratedIsometricAction_leftFixed` implies that every vector in the image of the ambient operator is fixed there. Together these results supply the two operator hypotheses of the linear trace weight expansion for such tests.
