# Normalized masses in a finite power class

Fix a uniformizer \(\varpi\), a nonzero natural number \(n\) in the field and a unit \(\xi\) of the field. The power class of \(\xi\) is cut at \(|t|\geq|\xi|\). The cut is the disjoint union of the dilates of \(\mathcal O^{\times n}\) by \(\varpi^{-nk}\xi\) for \(k\geq 0\). The order in the \(k\)-th piece is \(\operatorname{ord}(\xi)-nk\).

For \(u>0\), `kpFinitePowerTailMeasure` weights additive Haar measure on this cut by \((1-|\varpi|^{nu})|t|^{-1-u}\) and pushes it through inversion. The integral of the unnormalized density over the \(k\)-th piece is \(\mu(\mathcal O^{\times n})|\xi|^{-u}|\varpi|^{nuk}\) by additive Haar scaling. Summing the resulting geometric series gives the exact mass in `kpFinitePowerTailMeasure_univ`.

Every open neighborhood \(U\) of zero contains the inverse of a smaller tail in the same class. The proof replaces \(\xi\) by \(\varpi^{-nk}\xi\) for sufficiently large \(k\), using the order bound for membership in \(U\). The measure of \(U\) lies between the total masses computed using these two representatives, both of which tend to \(\mu(\mathcal O^{\times n})\) as \(u\) tends to zero from above.

`KPFiniteEulerTailConcentrationStatement` uses additive Haar measure on the Borel space and requires \(n\ne 0\) in the field. The Euler ratio is \((1-|\varpi|^{nu})/(1-|\varpi|^{1+nu})\). The extra denominator tends to \(1-|\varpi|\). By `measureReal_unitPowerSet`, dividing the limiting mass by this value gives \(|n|/n\) for volume-one Haar measure and a field containing \(n\) distinct \(n\)-th roots of unity.

The computation is the individual power-class part of the shell argument in `KPRankOneResidueLimit` for Kazhdan and Patterson, *Metaplectic forms*, journal pp. 65–66.
