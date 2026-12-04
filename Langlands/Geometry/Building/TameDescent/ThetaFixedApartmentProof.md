# The fixed apartment of a maximal split torus over the maximal unramified field

`Langlands.Geometry.Building.thetaFixedApartment` proves
`Langlands.Geometry.Building.ThetaFixedApartmentStatement.{u}`. The
setting is that of the statement: \(F\) is a nonarchimedean local field
and \(K = F^{\mathrm{ur}}\). A finite group \(\Theta\) **of order prime
to the residue characteristic of \(F\)** acts on a connected reductive
group \(H\) over \(K\) and on the reduced building of the supplied
building data by compatible chart isomorphisms. \(G\) is a connected reductive open subgroup of the
represented fixed group, and every split central torus of \(G\) maps into
the center of \(H\). The conclusion gives a normalizer-equivariant affine
map from the reduced apartment of the maximal split torus \(S\) of \(G\),
followed by a translated chart of \(H\). The image of this chart is the set of points of the reduced building of \(H\) fixed
by the finite action and by the bounded points of \(S\).

The proof first finds a common fixed point in a chart carrying \(S\).
Preservation of split central tori yields the induced injection on
reduced translation spaces. The affine slice through the common point
is fixed, by cocharacter-point translations and interpolation, and the
units of \(S\) fix the chart. Conversely, put a common fixed point and
the chosen origin in a common chart carrying \(S\). Their displacement
comes from the cocharacters of \(S\) by `thetaFixedDisplacement`. This
is where the order hypothesis enters. `thetaFixedDisplacement` uses it in
the fixed-residue split-rank bound `fixedResidueSplitRank`, which needs
the order of \(\Theta\) to be invertible in the valuation ring.
Transport of cocharacter directions for the identity building
isomorphism identifies the resulting point with one in the original
slice.

The normalizer preserves the common fixed locus. Transport along its
action on the building gives the usual normalizer derivative on the
reduced translation space. `unramifiedNormalizerAffine` compares the
centralizer translations and averages the displacement difference over
the relative Weyl group. The resulting affine map with corrected origin
has the same fixed image and gives the required equivariance.

The statement is the reduced-building form of Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Proposition 12.1.4 and
Corollary 12.1.5(2), printed pp. 438–439 (PDF pp. 469–470), Proposition
12.4.1 in the corrections of 1 November 2024, PDF p. 47, and Proposition
12.4.6, printed pp. 447–448 (PDF pp. 478–479). The proof of the displacement
bound also uses the integral fixed-group method of Prasad–Yu, *On finite
group actions on reductive groups and buildings*, §§1.1–1.6.
