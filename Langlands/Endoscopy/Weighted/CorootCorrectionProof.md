# The Weyl norm and the exponent of the Galois differences

`corootCorrection` proves `CorootCorrectionStatement` for the choice
of correction described in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §2.1, p. 122. It supplies the order conditions of the
chart in §4.2, p. 142.

First consider a point $y$ of the split pinning torus whose image in
the group is central. Each root reflection on the character lattice
is induced by a normalizing point. Conjugation by its inverse fixes the
image of $y$, so the torus inclusion being a monomorphism gives
$(s_\alpha\chi)(y)=\chi(y)$. Induction on the Weyl group $W$ extends
this equality to all of $W$.

If $y$ also belongs to `corootPoints`, each invariant character takes
value one on $y$. Indeed `DiagramCentersProof.weyl_fixed_iff` gives
zero pairing with each coroot, so the character composed with any coroot
is the trivial homomorphism. Apply this to the character
$\sum_{w\in W}w\chi$. The first calculation shows that
$\chi(y)^{|W|}=1$ for every $\chi$. The coordinate projections of a
splitting separate points, so $y^{|W|}=1$.

The action of $W$ on the character lattice is faithful. If $p$ divided
$|W|$, Cauchy's theorem and `PinnedOrder.lattice_dimension` would give
rank at least $\varphi(p)=p-1$. Applying `PinnedOrder.geometric_bound`
to the split pinning torus rules this out, since then $p e_F+1<p$.

Finally the corrected and uncorrected automorphisms both commute with
the Galois action, so `FinitePinnedChart.central` gives centrality of
$\sigma(t)t^{-1}$. The hypothesis on the Galois orbit puts this element
in the image of `corootPoints`. The preceding calculations give the
exponent and its coprimality, and `TwistedLeviModel.coprime_pinned_order`
supplies the remaining component order condition.
