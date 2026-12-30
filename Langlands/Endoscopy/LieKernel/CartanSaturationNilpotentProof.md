# Nilpotent descent for the local saturation bound

The theorem `CartanSaturation.nilpotentDescent` proves `CartanSaturation.NilpotentDescentStatement`. It extends the assumed local estimate at points with nonnilpotent adjoint to all of $L$, using the normal slice, integral weight and chart hypotheses of that statement.

Write $d=\dim L$, $t=\dim T$ and $r=\operatorname{rank}(\operatorname{ad}e)$. For the zero algebra, a nonempty parameter set is the whole space and the half-discriminant is one. The ratio of the total Haar masses gives the bound. Otherwise induct on $d-r$. Points with nonnilpotent adjoint are covered by hypothesis, and points of rank greater than $d-t$ have a neighbourhood disjoint from every regular saturation.

For nilpotent adjoint and $r\le d-t$, take the complement $W$ and grading from `exists_grade`. Choose a uniformizer $a$ and use the dilation $D=D_a$ on $W$ of determinant $a^{2d-r}$. Apply `SliceChart` to obtain a compact open neighbourhood $V$ of zero in the region where nonzero slice parameters giving nilpotent adjoints strictly increase the rank. Put $A=V\setminus DV$. This is compact since $D$ is an open equivalence, and $0\notin A$.

The chart applied to $A$ produces a compact ambient set $K$ inside the saturation of $e+A$. Rank and nilpotence are invariant under the saturating automorphisms. Thus all points of $K$ with nilpotent adjoint have rank greater than $r$, giving their local bounds by induction. The remaining points have local bounds by hypothesis. Hence `summedBound_of_annulus` applies to $K$ with exponent $2d-r$.

To pass to $V$, `cover_box` gives the inclusion
$$
V\subseteq\bigcap_{n\ge0}D^nV\ \cup\ \bigcup_{n\ge0}D^n A.
$$
Indeed a point missing all $D^n A$ belongs inductively to every $D^n V$. This argument requires no nesting of the boxes. The intersection has Haar measure zero because the measures of $D^nV$ are $|a|^{n(2d-r)}\sigma(V)$, tending to zero as $2d-r\ge d>0$.

On $D^n A$, the identity in `lift_dilate` and `sat_pullback` replace membership of $e+D^nw$ in $\operatorname{sat}(B)$ by membership of $e+w$ in $\operatorname{sat}(a^{-2n}B)$. Subadditivity and linear change of variables give the slice estimate `slice_bound`. The chart uses the same measure factor for $V$ and $A$. Multiplying the slice estimate by this factor identifies its left side with the volume on a neighbourhood of $e$ and its right side with the sum on $K$. The summed estimate proves the desired bound uniformly in $B,\delta$.
