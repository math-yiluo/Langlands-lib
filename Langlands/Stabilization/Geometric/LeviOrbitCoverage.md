# Surjectivity on ordinary orbits in a regular stable class

Let $m:M\to G$ be a Levi embedding of global K-groups over a number
field, and let $V$ be a finite set of places containing all the infinite
places. Fix regular stable classes $\delta,\epsilon$ for $M,G$ with their
respective central data. Suppose an injection $\varphi$ from the ordinary
orbits of $\delta$ to those of $\epsilon$ sends each orbit $b$ to one
containing $m(X)$ for **every** lift $X$ of $b$.

`LeviOrbitCoverageStatement` assumes the two coset descent statements,
regular Levi conjugator reflection, inner change of frame, Levi index
coverage, rational lifting across Levi components and orbit factorization.
For any lift $X$ of any source orbit and any target orbit $d$, it gives
a source orbit $b$ and a lift $z$ of $b$ such that
$$
 \varphi(b)=d,\qquad z_v\sim_{\mathrm{geom}}X_v\quad(v\in V).
$$
Here the local conjugacy uses the frame of $M_v$ before taking the
quotient by central translations. In particular $\varphi$ is surjective.
At each place $v$ the numbers of distinct ordinary projections of the
two classes agree.

This derives the orbit coverage needed when comparing the regular
stable sums in Arthur, *A stable trace formula I. General expansions*,
§1, pp. 16–22, (1.4), (1.6), (1.7), using the K-group and Levi structure
in §4, pp. 51–53. The assertion concerns the orbits. The measures on
those orbits still have to be compared.
