# A labelled contour shift for the full block sum

`HasClearedDiscGrowth` gives a coefficient condition for the aligned contour shift. For each point of the closed strip take a complex disc in the direction `blockDirection` of radius $R$ times the number of coordinate pairs of difference one. The discs must lie in $U$. Writing $Q$ for `alignedDenominator`, the required estimate at points of these discs with $Q(s)\ne0$ is

$$\lVert Q(s) g_i(s)\rVert \le B(1+\lVert s\rVert)^N$$

with uniform $R>0$, $B\ge0$ and $N\in\mathbb N$. The estimate uses neither a height translation nor a test profile.

`HasClearedDiscGrowth.stripBounds` proves `HasAlignedStripBounds` for every translated combination `slotTerm`. The coefficient after removing the Laplace factors is the product of the residual pole polynomial, $Q(s)g_i(s)$ and the translation character. The estimates of `GeneralLinearResidualIntervalDiscBounds` bound the character uniformly, add at most $|P|$ to the polynomial degree from the set $P$ of selected interval pairs, and convert this to growth in the imaginary Euclidean coordinates.

`blockSum_shift` applies `groupedEntry_shift` to this expansion of `blockSum`. The profile is smooth and compactly supported. The pairs are oriented and join intervals carrying the same cuspidal label. In addition to the growth condition it assumes the sign change for unweighted coefficients on the aligned equality hyperplanes off $Q=0$, and a holomorphic extension of $Q$ times the full translated sum on the open set $U$ for each pair of translations. These hypotheses yield `slotTerm_aligned_cancellation`.

The shift moves a singleton against all other intervals with common positive slope. Every surviving pair starts at this singleton. The crossing centres are distinct with pairwise distances below $1/2$, and all indicated poles lie strictly between the walls. Equality of labels gives the required rank equalities and the labels at each crossing. Reindexing by `blockSum_eq_sum_slotTerm` gives the upper wall pairing as the lower wall pairing plus the sum of the transverse residue pairings, each on a labelled chart with one fewer interval. The factor for the crossing of $j,h$ is

$$2\pi\sqrt{m_j m_h/(m_j+m_h)}.$$

This is a conditional identity for arbitrary coefficient families. It leaves the analytic hypotheses and the identification of the transverse residues with new coefficient families to be established for the particular operators in an application.
