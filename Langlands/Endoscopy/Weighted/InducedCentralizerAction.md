# Centralizer characters at an induced parameter

This comparison is derived from the toral description of induction for
Halleck-Dubé, Lemma 16.20, pp. 158–159. It concerns the base subsystem
and applies at any regular parameter for which the two charts are given.

Let $X$ be the original toral point and $e$ the character identification
in the induced datum. The charts $A,H$ use $X$ and $X\circ e$, respectively.
`RootInduction.centralizerCharacters` is the linear equivalence
$A_{\mathrm{char}}\circ e\circ H_{\mathrm{char}}^{-1}$ from geometric
characters of the induced centralizer to those of the original centralizer.

To check equivariance, `centralizer_action` writes the Galois action in
each chart as the given action on the root datum followed by a Weyl
correction. Transport the induced correction to
the original lattice via the restriction equivalence. The quotient of the
two resulting transformations lies in the original Levi Weyl group by
inclusion of the inducing roots and the twist condition. Both transformations
give the same Galois translate when evaluated by $X$. Freeness at a regular
point forces equality. Unwinding the two charts yields
`centralizerCharacters_galois` on the actual character lattices.
