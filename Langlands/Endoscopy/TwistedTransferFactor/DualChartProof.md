# The two orbit sums and their evaluations

`dualChart` proves [DualChartStatement](DualChart.md). The pinning transports the root and coroot at each index to those at the permuted index. Reindexing each finite sum by the permutation of its cycle proves that both sums are fixed.

For the source torus the first identity gives $N\alpha\circ A=N\alpha$. Two lifts of the same point differ by an element $s A(s)^{-1}$ by the kernel condition of the norm chart. Evaluating the fixed character on this element gives $1$, proving `rootNorm_eq`.

The endoscopic dual torus lies in the kernel of the Weil projection on the endoscopic extension by the dual splitting condition. By the datum's centralizer equality, its points therefore commute with the twisted matrix. Conjugate by $g$ and commute the resulting torus points with $j_G(s)$ to see that the twist fixes their images.

Finally write $\widehat A(v)$ for pullback on dual points. Expanding the twisted conjugation formula and using injectivity of the source torus embedding gives $s'=vs\widehat A(v)^{-1}$. Evaluating at the fixed sum of coroots cancels the two factors involving $v$. This proves `DualChart.corootNorm_eq`.
