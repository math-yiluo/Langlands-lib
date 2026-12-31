# Transverse regularity for an unramified gallery

This is a sufficient geometric criterion in the common-Levi reduction of AGIKMS v3, §§1.7–1.8 and 2.1–2.3. It uses the weight product of Appendix A.6 in the normalization of Arthur (2013), §2.3, (2.3.8)–(2.3.10) and Proposition 2.3.1 under its induction hypotheses.

For a given unramified gallery, `Transverse` asks for a continuous complex linear coordinate for each ordered adjacent pair. The coordinate restricts to the identity on the chosen parameter line. Its kernel annihilates all Iwasawa heights of the target radical computed in the source parabolic. Returning to the line at the given coordinate also preserves every block exponent in the difference of nilradical weight sets. This allows multiple weights on the same wall.

`Transverse.regularWalls` uses the based integral neighborhood of the source chamber. The height condition there gives equality on compact restrictions for parameters of equal coordinate by `RadicalHeight.localFibres`. The product formula gives equality of the inverse normalizing scalars term by term, even at zeros. On the line this scalar is meromorphic, and `CellGallery.normalized` supplies the regular normalized entry at zero for a finite chamber set. Joint regularity now follows from `LocalFibres.regularEntry`, using the analytic right translations given by the height data on both sides.

`transverse_ordinary` and `transverse_exceptional` apply the adjacent criterion for existence of the joint value and the respective comparison on the line. They retain the gallery hypotheses, the signed transport and inversion conditions, standardness of the Levi, and the two checks on changed test windows. In the exceptional case the target functional includes the residual conjugation.
