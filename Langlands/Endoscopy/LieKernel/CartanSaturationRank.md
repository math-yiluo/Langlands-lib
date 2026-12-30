# Adjoint rank and homogeneous invariants

This module gives two ways to localize the volume estimate on a transverse annulus. Put $d=\dim L$, $t=\dim T$. A Lie automorphism conjugates adjoint operators, so it preserves rank and reflects nilpotence. Each point in the saturation of a regular parameter set has rank $d-t$ by the kernel condition and rank-nullity (`rank_sat`).

For `eventually_rank_ge`, fix $z$ and put $R=\operatorname{im}(\operatorname{ad}z)$. Choose a section $s$ of $\operatorname{ad}z$ onto $R$ and a retraction $p$ of the inclusion of $R$. The endomorphism $p\circ\operatorname{ad}y\circ s$ of $R$ is the identity at $z$. Its determinant is continuous in $y$, so it stays nonzero near $z$. This forces $\operatorname{rank}(\operatorname{ad}y)\ge\dim R$ there. In particular, if $\dim R>d-t$, that neighbourhood misses every regular saturation and admits bound zero (`bound_of_high_rank`).

For an adjoint operator that is not nilpotent, some coefficient of its characteristic polynomial in degree $i<d$ is nonzero. Otherwise monicity and the degree force the polynomial to be $X^d$, contradicting Cayley–Hamilton. The coefficient in degree $i$ scales by $c^{d-i}$ under $y\mapsto cy$ for $c\ne0$. Thus its absolute value can distinguish different dilation scales even when rank alone cannot separate the point from the saturation.
