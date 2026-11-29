# Induction in stages for relative block parabolics

For nested standard block parabolics \(P_C \subseteq P_B\), each block of \(C\)
lies within a block of \(B\). The elements of the unipotent radical of \(P_B\)
have identity diagonal blocks for \(B\), so they also belong to the
unipotent radical of \(P_C\). Factoring an element of \(P_B\) into its
unipotent and block diagonal parts shows that \(P_C\) is the preimage of
`relParabolic E B C` under the Levi projection of \(P_B\). The Levi projection
of \(P_C\) factors through the relative projection `relProjection E B C`.

`ambientRelInductionStagesEquiv` applies `smoothSplitStagesEquiv` to these
projections. It identifies direct unnormalized induction from \(P_C\) to
`GL_n(E)` with induction first to the Levi product of \(B\) and then to
`GL_n(E)`. `relInductionStagesEquiv` applies the same construction to nested
relative parabolics inside a Levi product. Its map from the iterated induction
to the direct induction evaluates the inner section at the identity.

The section formula for `relInducedSigmaIntertwiner` applies the coefficient
intertwiner after composing the section with \(\sigma^{-1}\). Since
\(\sigma^{-1}\) fixes the identity, evaluation there gives
`relInductionStagesEquiv_twist`. The construction specializes the Library's
split-projection form of smooth induction in stages. The section formula is
the one in Henniart–Lemaire (2011), II.4.4 (printed p. 85), and Rogawski
(1988), §3 (printed p. 218), used here with unnormalized induction.
