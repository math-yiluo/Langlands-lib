# The regular germ in the normalization of the Whittaker cells

This is a derived comparison for the regular coefficients used in AGIKMS,
Appendix D, §§D.2 and D.4. The matrix kernel calculation uses mass in a
centralizer frame. The Whittaker filtration uses unit integrals on shrinking
cells in the Lie algebra of the character expansion. The assertion gives
one choice of regular terms for both calculations.

Start with a `GermModel` over a nonarchimedean local field of characteristic
zero and quotient orbital distributions at its regular representatives.
Identify the group and the space equivariantly with a matrix group acting
by conjugation on a matrix subspace over a finite extension. The pairing
becomes the matrix trace of a product followed by a linear functional.
The bracket is the commutator and the given injective frames parametrize
the full commuting subspaces. The image of the group Haar measure in the
matrix exponential chart agrees locally on compact open sets with the
self-dual measure for this pairing and the fixed additive character.

There are positive real multipliers, one for each regular term. Multiplying
its distribution and dividing its coefficient by the same multiplier
preserves each product on every test. The resulting germ model uses the
original character family, Haar measure, Fourier transform, chart, lower
terms, dimensions and representatives. Its regular distributions still have
quotient measures, the same supports and the same square homogeneity. Any
finite cone for the original germ remains a finite cone.

The corresponding matrix orbit terms have weight one. At each representative
there exists a compact open additive subgroup self-dual modulo the commutator
kernel for the orbit pairing. Its ambient self-dual volume divided by the
volume of its preimage in the centralizer frame is nonzero and gives the
frame mass. The orbital integrals agree on tests related by pullback.

For any regular index, assume the matrix representative is nilpotent, its
orbit admits a local section continuous at that point and the commutator
rank is the regular dimension of the germ. Take **any** compact open additive
subgroup self-dual modulo that kernel and its inverse image in the original
coordinates. For any sequence of nonzero scalars tending to zero, the
normalized regular distribution satisfies `OrbitPatch` on the translates
by the representative of the scaled annihilator of this inverse image.
This supplies the patch hypothesis in `WhittakerFiltrationStatement`.
The remaining subgroup and character hypotheses of that statement are
separate inputs.
