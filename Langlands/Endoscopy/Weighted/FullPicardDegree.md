# The row lattice inside the full degree lattice of the Picard action

Let $m$ act on the based datum, write $C$ for its cocharacter coinvariants, and let $\pi:Y\to C$ be the projection. Write $d:C\to\Lambda$ for evaluation on the invariant weights, so $\Lambda$ is their integral dual. As in `RelativePicardDegree`, suppose the geometric component group of a locally finite type commutative group scheme $G$ has been identified with $C$ by $f$. We want to use the whole action of $G(\bar k)$ in a presentation by local factors, even when the allowed heights lie in a smaller lattice.

`fullValue` sends a geometric point to $d$ of its component under $f$. The component projection and $d$ are surjective, hence so is this map. Its kernel is the image of the geometric points of `degreeGroup` by `mem_degreeGroup`. Consequently `fullRestriction` constructs a `DegreeFibre.Restriction` for any equivariant embedding of a space acted on by this kernel into the full space, provided the integral height there shifts by $d(\pi y)$ under any group element represented by $y$ on components.

For a center presentation $P$ with projection $q$, let $B_L$ be the saturation of its relations at $L$. Assume its elliptic equations are the monodromy relations and the target of $q$ is a rational vector space. The results `degree_zero_iff` and `ker_inf_saturation` give
$$
 \ker(d\pi)=B_\bot=\ker(q)\cap B_L.
$$
Thus $d(\pi y)=d(\pi z)$ exactly when $q y=q z$ and $y-z\in B_L$. For $a\in q B_L$ choose a lift $z\in B_L$. The homomorphism `toFull` sends $a$ to $d(\pi z)$. The equality criterion makes this independent of the lift and lets us use the sum of two lifts for additivity. In particular `toFull_iff` gives
$$
 d(\pi y)=\operatorname{toFull}(a)\quad\Longleftrightarrow\quad y\in B_L\ \text{and}\ q y=a.
$$
Applying this to a lift of the first of two elements with equal degrees proves injectivity. `fullValue_eq` identifies the full degree on `RelativeDegree.points` with the image under `toFull` of the relative value. Conversely, lifting the component of any point and applying the same criterion shows that a point has degree in this image exactly when it belongs to `RelativeDegree.points` (`fullValue_mem`).
