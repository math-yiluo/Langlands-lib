# Finding the patch by Baire category

`baireOrbitPatch` first constructs a compact open subgroup. Take a compact neighbourhood of the identity and a clopen neighbourhood $B$ inside it. Its left translation stabilizer $K$ is open. Indeed, by compactness of $B$ and continuity of multiplication, a neighbourhood of the identity maps $B$ into $B$, and intersecting with the inverse neighbourhood gives equality. The subgroup is closed by openness and lies inside $B$ since the identity belongs to $B$. Thus it is compact.

The Lindelöf property gives countably many cosets $yK$ covering $G$. Write the central image as a countable union of compact sets $E_n$. For each representative $r$, coset $yK$ and index $n$, consider
$$
\{ c k^{-1}(y^{-1} r y)k \mid c\in E_n,\ k\in K \}.
$$
These compact sets cover $X$. Their intersections with $X$ are closed in the nonempty locally compact Hausdorff space $X$. By Baire category one has nonempty relative interior, containing some $x$. For $t=y^{-1} r y$, if $x=e(w) k^{-1}t k$, then any point $e(z) l^{-1}t l$ in this piece equals $e(zw^{-1})(k^{-1}l)^{-1}x(k^{-1}l)$. This puts the entire relative neighbourhood in the required patch based at $x$.
