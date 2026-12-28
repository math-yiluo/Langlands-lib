# Harish-Chandra descent on ordinary local germs

For a semisimple point $\eta$ of $M$, Harish-Chandra descent compares
orbital integrals at $x\eta$ with those at $x$ in the connected
centralizer $R$. See Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, III.4.1, pp. 358–359. The local qualification on
the transpose matters when applying the weighted descent formula of
III.4.2, p. 361, in the setting of Arthur, *A stable trace formula III*,
§3, p. 31.

`CentralizerGermSliceStatement` isolates the passage from ordinary test
functions to orbital quotients and their local duals over a nonarchimedean
local field of characteristic zero. `CentralizerGermSlice` uses a `Slice`
identifying the group of $R$ with the identity component of the centralizer.
The centralizer is untwisted. Its distinguished fibre contains $1$,
and the ambient distinguished fibre contains $\eta$. On a specified
locus of regular $x$, the image $x\eta$ is regular and the semisimple
parameters are related by a given map taking the distinguished parameter
to the ambient one. At every sufficiently nearby parameter this map must
be continuous and the locus must detect vanishing of orbital germs.

Assume that for every test on $M$ there exists a test on $R$ realizing
the regular equations on this entire locus. The prescribed nonzero
scalars allow changes of Haar coordinates. Then there exists a linear
realization $c$ on the orbital quotients. For every such $c$ its
transpose carries geometric distributions at each sufficiently nearby
parameter to the corresponding ambient fibre, including at the
distinguished parameter. It sends the filter `nearClasses` at the
identity to the corresponding filter at $\eta$. On a single neighbourhood
in this filter it commutes with the ordinary Shalika projections and
agrees with the transpose of every other realization.

This is a derived local consequence of the regular equations. Construction
of the test functions, the detection hypothesis and weighted descent
remain separate geometric inputs.
