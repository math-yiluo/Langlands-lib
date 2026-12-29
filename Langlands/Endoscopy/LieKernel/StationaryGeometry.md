# Separation from the critical points on a regular orbit

`StationaryAlgebra.separation` provides the geometric estimate for the stationary phase calculation of Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), VIII. The proof uses a compactness argument in one extra dimension to control the entire rational orbit.

Let $O$ be the rational orbit of $x$ and $S=O\cap\ker(\operatorname{ad}y)$, with $x$ and $y$ regular. Let $U$ be any neighbourhood of the identity in the rational group. Write $N$ for a continuous nonnegative function on the Lie algebra which vanishes only at zero and is homogeneous for the residue-normalized absolute value. For some $c>0$ the estimate
$$
 N([y,w])^2\leq c\,N(w),\qquad w\in O,
$$
implies $w\in U\cdot S$.

## A closed subset away from the critical points

By `isClosed_orbit_of_regular`, the orbit is closed and hence locally compact. It is a Baire space. The rational group is sigma compact and acts transitively, so the orbit map at each point is open by `isOpenMap_smul_of_sigmaCompact`. The union of the translates of points of $S$ by $\operatorname{int}U$ is therefore open in $O$. Its complement $D$ in $O$ is closed even in the ambient Lie algebra and contains no zero of $A=\operatorname{ad} y$. This is the construction in `closed_away`.

## Compactness after rescaling

`compact_shell` constructs a compact set $K$ in the product of the field with the Lie algebra. It avoids the origin and meets every line through $(1,w)$. Choose a compact neighbourhood $L$ of zero avoiding the hyperplane with first coordinate $1$, and a contracting nonzero scalar $b$. Multiplying $(1,w)$ by successive powers of $b$ eventually enters $L$. The first such point lies in $K=L\setminus b\operatorname{int}L$.

Take a representation with injective differential and let $f$ be the sequence of characteristic polynomial coefficients of the differential. These coefficients are continuous and constant on rational orbits. In `uniform_separation` the compact subset of $K$ is defined by
$$
 (a,v)\in K,\qquad a\ne 0\implies a^{-1}v\in D,\qquad f(v)=f(ax).
$$
The implication defines a closed condition because its failure is open in the open chart $a\ne 0$. Every $w\in D$ has a representative $(a,aw)$ in this compact set, by equivariance of scalar multiplication and conjugacy invariance of $f$.

On this subset $Av$ cannot vanish. For $a\ne 0$ this follows from the definition of $D$. For $a=0$, equality with $f(0)$ means the differential at $v$ has the characteristic polynomial of zero. By `CommutingPerturbation.commuting_zero`, a vector with this property commuting with the regular toral element $y$ is zero. This would give the origin, which $K$ excludes.

Consequently the continuous function
$$
 \frac{N(Av)^2}{|a|N(v)+1}
$$
has a positive lower bound $c$ there. Evaluating at $(a,aw)$ gives $c|a|^2N(w)<|a|^2N(Aw)^2$. Cancelling $|a|^2$ gives the strict reverse inequality on $D$ and proves the assertion.
