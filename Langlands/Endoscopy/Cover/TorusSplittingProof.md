# Evaluating the corrected cocycles

`torusSplitting` proves `TorusSplittingStatement` for the splitting in
T. Kaletha, *Covers of reductive groups and functoriality*, arXiv
2209.14357v2, Construction 2.3.1 on p. 21. The classical hypotheses are
those recorded in `Langlands.Endoscopy.Cover.TorusSplitting`.

`dualPullbackExact` gives a locally compact extension since bounded cochain
lifting makes the indexed differential surjective. In `corrected_bounded`
the values of the corrected cocycle lie in the image of $V\times\Gamma$
under $(b,\delta)\mapsto\bar b\,c_y(\delta)$ for a compact set $V$
containing the values of the Weil cochain. This image is compact. The
ordinary torus unitary criterion now applies to the corrected cocycles.

`transpose_unitary` turns this family of characters of $U$ into a
homomorphism $\theta$ from $U$ to the dual of the discrete group of
indexed cochains. It is continuous in the compact-open topology because
its uncurried evaluation is continuous separately on each open slice
indexed by a cochain. On the kernel of the indexed differential,
`corrected_kernel` identifies the formula with the ordinary restriction of
dual torus cocycles. Functoriality then gives precisely the relation that
places $(d(u),\theta(u))$ in the evaluation pullback. This defines the
required lift. Its first coordinate is prescribed, and all values of the
second are prescribed, so it is unique with these properties.
