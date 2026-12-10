# The bottom highest weight of a compact Cartan tensor product

`HasLowestCompactCartanHighestWeight` expresses multiplicity one at a specified highest weight and bounds all the highest weights by positive-root sums from it. The set \(P\) of roots used to test a highest weight can be any subset of the positive roots \(\Delta\).

Suppose the first factor has this property at \(\nu_0\) and the finite-dimensional second factor has a weight decomposition with a bottom line at \(\eta_0\) and with weights shifted from \(\eta_0\) by sums from \(\Delta\). The highest weights of the tensor product are positive-root shifts of \(\nu_0+\eta_0\). At \(\nu_0+\eta_0\) the highest weight space has dimension at most one.

The proof uses the tensor highest-weight bound used in Knapp, *Representation Theory of Semisimple Groups* (1986), printed p. 462 and Chapter IV, Problem 13. For the multiplicity bound it chooses a weight basis of the second factor containing a generator of its bottom line. At a nonzero highest weight tensor of weight \(\nu_0+\eta_0\), a nonzero coefficient of minimal second-factor weight must lie at that line. A larger weight would place the corresponding first-factor highest weight below \(\nu_0\) along the positive chamber element. Projection to the bottom coordinate thus gives an injection into the first factor's highest weight space at \(\nu_0\).
