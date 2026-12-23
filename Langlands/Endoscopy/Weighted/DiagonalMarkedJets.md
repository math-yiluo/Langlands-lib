# Frobenius constraints at the two chosen branches

Suppose arithmetic Frobenius $F$ moves a branch $o$ to $o\cdot\xi$. Then `fits_iff_twistedJet` identifies the stabilizer condition of `DiagonalOrbitJets` with the single relation at each order

$$F(v_j)=M_\xi v_j.$$

The proof uses freeness of deck translations to show that two stabilizer elements with the same Galois component coincide. The element $(F,\xi^{-1})$ fixes $o$, and its powers project onto the Galois group. Thus it generates the stabilizer. Applying the coefficient action to the equality of the two translates of $o$ gives the displayed equation. Conversely that equation implies invariance under $(F,\xi^{-1})$ and hence all its powers.

In particular the marked branch on the chart $y=1$ uses the primitive multiplier, and the marked branch on $x=1$ uses the identity. At the latter branch coefficients in the ground field always satisfy the relation. At a branch with trivial stabilizer there is no restriction on the coefficients over the splitting field.

`eventually_threeJets` realizes such data by compatible sections of degrees $m d_i$ for every sufficiently large $m$. It assumes a third branch over the parameter origin on $x=1$ whose stabilizer is trivial and whose orbit misses the chosen branch there. One first sets the data on the two marked orbits by `Fits.replace`, starting with zero. Replacing the third orbit leaves the two previous prescriptions unchanged. The uniform interpolation of `DiagonalJetSections` applies to the resulting data. The jet lengths on $y=1$ and $x=1$ can differ, and the bound is independent of the third branch and all three prescriptions.
