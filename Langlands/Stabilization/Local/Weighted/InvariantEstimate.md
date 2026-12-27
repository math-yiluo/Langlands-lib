# Perturbed rows of the invariant recursion

`PerturbedRows` records the incidence data used to pass from the recursion of Mœglin–Waldspurger, volume 1, II.1.6, pp. 197–198, to II.1.7(2)–(3), p. 198. Fix a point $p$ of $M$, a perturbation chart $A$ and the compact recursion `I` for $M$ in $G$. Write $Z_l$ for the larger Levi of split space $l$ and $Y_k$ for a proper intermediate Levi of the original recursion. Each $Z_l$ is identified inside $G$ by the image of the twisted space in Arthur's larger-Levi chart. The group and space embeddings through $Z_l$ compose to those of $M$ in $G$.

The translated geometric input $d_l(t)$ is eventually carried by the orbit of the image of $\operatorname{cen}(t)p$ in $Z_l$. The row `ambient l` has its own proper Levi list. The map `index l` sends this list to the original one by matching images in $G$. For an index $k$ in its range, `middle` embeds $Z_l$ in $Y_k$ compatibly with the space maps into $G$. The base and branch recursions have bottom Levi $M$ and $Z_l$ respectively and ambient group $Y_k$.

`slice` takes the component of $\phi_{Y_k}(f)$ at the height of the image of $p$. Denote this compact quotient class by $x_k(f)$. `term` evaluates the branch on $d_l(t)$ and a compact class $x$, with value zero off the range of `index l`. With $c_l(t)$ the Levi correction from `PointPerturbation.modifiedFamily`, the two sums `approximation` and `proper` are

$$ P(f,t)=\sum_l c_l(t) I_{Z_l}^G(d_l(t),[f]),\qquad
P_k(x,t)=\sum_l c_l(t)\operatorname{term}(l,k,t,x). $$

`Compatible` requires that the original lower terms agree with the base rows at $x_k(f)$. For each fixed $f$, eventually in general position the ambient noninvariant terms must be the measured `perturbedJ` integrals and their lower terms must give the corresponding branch values at those same components. This comparison includes the choice of measures and the identification of the almost compact restrictions. Carrying by an orbit alone does not fix a scalar normalization.
