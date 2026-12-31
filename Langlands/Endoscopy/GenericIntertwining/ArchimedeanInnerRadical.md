# Split direction and signed reflection in the inner flag

This is the geometric input of the split rank one calculation for linear groups in AGIKMS v3, Theorem 1.8.1 and §§2.1–2.3. It uses the signed lift from §1.7 and the two-step flags of `ArchimedeanInnerFlag`.

The inner split part is diagonal by the intersection of the outer block condition and the inner grading condition. If its two entries at `i,j` coincide, its elements are scalar on the outer blocks. Hence they belong to the outer split part. The outer split projection vanishes on the inner Lie algebra and fixes the outer split part, so such an element is zero. Subtracting an appropriate multiple of the grading, determined by half the difference of the two real entries, proves `inner_span`.

The radical has a coordinate in the ground field, so its Lie algebra is nonzero by the exponential homeomorphism. Its root space decomposition gives a positive root. The trace dual of this root is a multiple of the grading, necessarily positive by evaluation at the grading and positivity of its trace square. This gives `positive_axis` and completes `radical`, the `SplitRadical` for the two-coordinate inclusion.

The signed Weyl element negates the grading and preserves the split part. Thus it gives an inner `reflection`, whose ambient representative is the Tits lift of the adjacent swap by `reflection_rep`. For `real_position` and `complex_position`, the restriction of the lower character of the complete flag is the required negative-coordinate character. The result is a `RootPosition` on the refined pair, with the identity as both long representatives. Comparison of the refined chamber with the complete flag is a separate step.
