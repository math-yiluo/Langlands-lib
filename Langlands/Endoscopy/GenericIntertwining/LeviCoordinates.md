# The coordinate of a separating Levi

The normalizing product of AGIKMS v3, §1.7 and Appendix A.6, uses the rank-one factors of Arthur (2013), §2.3, (2.3.8)–(2.3.10). This calculation explains why several changed weights can be treated using just one coordinate at an adjacent step of §§2.1–2.3.

For a nonzero restricted positive coroot $\alpha$, `CentralCoordinate` requires the cocharacters of the split center in its kernel to be central in the specified larger Levi $T$. Write $w_i$ for the block characters and $a_i=\alpha(w_i)$. For $w_i$ in the split center, $a_i w_j-a_j w_i$ belongs to that kernel. By the definition of `leviWeights`, every weight $\beta$ for $T$ vanishes on this combination. Thus the two rows $a_i$ and $b_i=\beta(w_i)$ have all two-by-two minors zero.

For a direction $d$ with $a(d)\ne0$, `wallProjection` gives the linear form $s\mapsto a(s)/a(d)$. Its restriction to $d z$ is $z$. Expanding $a(s)b(d)=b(s)a(d)$ as a double sum proves that the projection back onto the line preserves $b(s)$. This works without dividing by a coefficient of the individual weight.

`CentralCoordinate.preserves` applies `WeightPartition.mem_iff` to a singleton set of separating Levis. Each changed weight is then a weight for $T$, and its block exponent is preserved. Existence of a central coordinate and membership of the block characters in the split center are geometric hypotheses.
