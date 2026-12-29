# Chamber hit masses from untruncated twisted objects

Let $A$ be a chamber partition of a height block $B$. `CellIndex` records a class $c$ of the block and a cell $j$ in that class. For a height $g$ in the truncation lattice $\Gamma$, `HitAdmissible` means that $g+\xi$ belongs to the face body at the sample of the cell. With a class map $i$ into the additive twist group, `hitEquiv` assigns to an admissible pair the twist $l=-i(c)$ and the hit $(c,j,g)$ at $l$. Forgetting the twist gives the inverse, since every hit at $l$ already satisfies $i(c)=-l$.

For cells with `UnitCoeffLabels` and heights based at $P$, `based_hit_iff` expresses this test by the actual convex hull. Suppose $x$ belongs to the cell and $Y$ assigns a projected height to every chamber, with $Y(P)=g$ and differences from $P$ equal to the projected differences of the heights of $x$. Then the test is equivalent to
$$
   \xi\in\operatorname{conv}\{-Y(U): Q\subseteq U\}.
$$
Indeed the compact label set in the cell is nonempty, so one may use `survives_hull` of `TruncatedTwistLabels` with any element of it. The test itself depends only on the cell and height.

For `hitLabelling`, take an action on geometric points over a finite field $k$, of a group scheme $G$ on a scheme $Z$, both quasi-compact and locally of finite type. Suppose it is the degree restriction of a group $Y$ acting on $M$ as in `DegreeFibreDecomposition`, with degree group $\Gamma$. Require compatibility of the two inclusions with Frobenius and invariance of the integral height $t$ under Frobenius. Label the **untruncated** twisted groupoid invariantly by `CellIndex`. The following are inputs.

* The underlying point of a twisted object lies in the image of the restricted space exactly when its label and height satisfy `HitAdmissible`.
* If a geometric group element maps to the twisting element of an object in class $c$, its twist index is $-i(c)$.
* For each label $(c,j)$ the full fibre $C_{c,j}$ is finite and satisfies
$$
   \#G^0(k)\,\operatorname{card}(C_{c,j})=b q^r A.\operatorname{mass}(c,j),
$$
where cardinality includes automorphism denominators and the first factor is `neutralOrder k G k`.

The restriction lifts to twisted points. By `mem_extend`, the fixed-point equation and Frobenius invariance of height force the twisting element to have degree zero. Thus membership in the restricted twisted space is tested on the underlying point. Apply `levels` of `DegreeFibreMass`, reindexed by `hitEquiv`. The hypothesis on twists gives exactly `indexWeight` as the first coordinate. For any hit, `level_mass` identifies its indicator sum with the cardinality of the corresponding untruncated fibre. Multiplying by the neutral order gives the mass required by `TwistAverage.HitLabelling` in `ChamberTwistMass`. This construction allows the fibres of different cells to have unrelated stabilizers.
