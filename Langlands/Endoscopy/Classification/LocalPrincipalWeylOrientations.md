# Ordering paired coordinates at principal Weyl labels

`PrincipalCuts.WeylOrientationsStatement` links the finite labels of
`LocalPrincipalSigns` to the matrix conditions of `LocalPrincipalPairedNorm`.
This is an internal comparison for Xu (2017), Appendix A, pp. 946–950,
where the Levi transfer in (A.2) uses relevant Weyl double cosets and
Proposition A.1 counts their contributions. The statement uses the given
cut model of those labels. It does not derive that model from the double
cosets.

Take an odd special orthogonal, symplectic or even orthogonal index of rank
$n$, with ordinary kind $l$ and dual kind $l^\vee$. For a cut with nonempty
`weyl`, suppose the two paired weight systems agree on the left and the
cut is middle exactly when the dual degree is positive and no dual block
has weight zero. These are the comparison properties supplied for a
reflection-stable cut by `CutWeightsStatement`. Only these properties of
the cut and weights are needed here.

The ordering `weylOrder` is standard at `false`. At `true` in even
orthogonal coordinates of positive rank it interchanges the two central
positions. In all other cases it is the identity. The statement asserts
`Orientations` for this family, including the negative permutation sign
when the even rank is positive and every left weight is nonzero. This uses
the Weyl labels before projection to ordinary parabolics, even when the
two choices project to the same parabolic.

Over any characteristic-zero field let $g_j$ be the permutation matrix
`weylBasis` of the ordering $\tau_j$. The change $x\mapsto g_j^{-1}xg_j$
preserves membership in `ordinaryMatrices` in both directions and sends a
diagonal with entries $a_i$ to the diagonal with entries $a_{\tau_j(i)}$.
For distinct labels $i,j$, the relative change $g_i^{-1}g_j$ preserves the
antidiagonal pairing and has determinant different from one. Realizing
the transfer charts in these bases is a separate geometric input.
