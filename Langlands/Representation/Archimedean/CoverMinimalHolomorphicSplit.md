# Holomorphic split approximate identities

`CoverMinimalHolomorphicSplitData` collects a compact neighborhood of a prescribed compact parameter set, a localized seed, and a family of induced generators with a fixed compact restriction. It includes a positive lower bound for the norm of the Schur scalar and uniform approximation estimates in all compact left seminorms. The error in the seminorm of order \(m\) is bounded by the seminorm of order \(m+1\) times an exponentially decaying scalar.

The compact representation supplies a covariant section with finite orbit span and nonzero value at the identity. `nonempty_coverMinimalHolomorphicSplitData` first chooses a compact neighborhood and obtains a threshold for holomorphy of the opposite-chart mass integral. The smooth approximation theorem supplies a determinant power \(N\) above the threshold and a localization power \(J\). The powers \(J\) and \(J+N\) applied to the section give the normalized seed and the compact restriction of the induced generator, respectively. Finite orbit span and covariance survive localization.

The Schur scalar is nonzero throughout the compact neighborhood. Its nonvanishing and the mass holomorphy give a holomorphic normalization on the interior. `CoverMinimalHolomorphicSplitData.differentiableOn_split` then gives holomorphy of each split operator on the space of continuous sections in the operator norm.

The construction combines the estimates of Bernstein–Krötz, §12.1.4, with differentiation of the opposite-chart mass integral. The uniform seminorm bounds provide the input for the successive corrections in §12.1.5.
