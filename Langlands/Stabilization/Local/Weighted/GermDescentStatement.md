# Descent of the endoscopic weighted germ

`GermDescentLaws` formalizes the passage from expansions on individual Levi data to the expansion on the original Levi in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.6(5)–(7), pp. 269–270.

For a tuple $\delta$ of distributions on the stable test quotients at the Levi data, put

$$\tau(\delta)=\sum_i T_i^*(\delta_i),\qquad v(\delta)=\sum_i h_i(\delta_i).$$

Here $T_i$ is the test transfer in `E i` and $h_i$ is the maximal term of the corresponding weighted expansion. The filters $K_i$ govern the expansions on those quotients. The filter $H$ describes allowed nearby tuples, with all projections tending to the corresponding $K_i$. The hypothesis $F\leq\tau_* H$ means that for each set of tuples in $H$, its image contains a set in $F$. In the application this is the local lifting input from transfer and support control in (5). The statement also assumes that the whole integral $I$ and the proper term $P$ are given on such tuples by the sums of the integrals $J_i$ and proper terms $Q_i$, respectively. The latter is the inductive input at proper Levi spaces.

The linear representative $g$ obtained by projecting $I-P$ gives the expansion on $F$. If the local test quotient at the output classes is finite-dimensional, $v(\delta)=g(\tau(\delta))$ on a single set in $H$. In particular two tuples in this set with the same image give the same value as distributions. The germ on $F$ is unique, and vanishes when all the input germs vanish. No choice of a linear or continuous section of the sum of transfers is required.
