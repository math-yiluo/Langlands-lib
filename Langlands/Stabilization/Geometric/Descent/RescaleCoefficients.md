# Changing coordinates in the coefficient recursion

The two recursions are those of James Arthur, *A stable trace formula
I. General expansions*, §7, (7.1)–(7.4), with the transfer coordinates
of §5. The reason for tracking this change is the choice of distributions
in *A stable trace formula II. Global descent formulas*, §1, and the
restriction to noncentral semisimple parts in §2, Proposition 2.1.

Let \(s_g\) be a nonzero complex scalar for every invariant label.
`CoefficientFamilies.rescale` replaces the invariant vectors \(A_g\)
by \(s_g A_g\) and computes the new input coordinates by synthesizing
the original invariant distribution and taking its coordinates in this
new basis. Each auxiliary transfer retains the original group data,
basis, image, weight and relation on tests. The proof of
`AuxiliaryTransfer.rescale_matches` treats an absent image and a
specified image separately. The latter still denotes the same
endoscopic form. Lower coefficients and their support data are unchanged.

For either geometric range and in every part, the proper sum is thus
unchanged. Synthesis of the new invariant input returns the original
distribution, so subtracting the proper sum gives the same residual.
Its coordinates in the endoscopic basis are unchanged. The endoscopic
distribution, with or without the distinguished term, is therefore
unchanged too. `rescale_invariant` and `rescale_endoscopic` give the
factor \(s_g^{-1}\) on the two sets of invariant coordinates.

The support conditions `EllipticInputs` are equivalent before and
after the change. In the definition of the extended elliptic set,
nonvanishing of an inverse transfer entry is preserved because it is
multiplied by \(s_g\). The other alternative uses the unchanged auxiliary
image. This preserves the extended elliptic set and its stable subset.
Nonvanishing in the forward matrix is preserved by the reciprocal
factor, so the invariant labels in those rows are unchanged as well.
Consequently their semisimple support, admissibility and centrality in
the quotient are unchanged.

Cancelling \(s_g^{-1}\) in the coefficient equality and using unchanged
stable coordinates for the vanishing assertion proves equivalence of
the two formulations of Global Theorem 1 under the coordinate change.
`rescale_noncentral` and `rescale_central` prove the same equivalence
on each of the two domains separately. These equivalences require no
initial comparison theorem.
