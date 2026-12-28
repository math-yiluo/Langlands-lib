# Torus projection at an exceptional pair of roots

This is a coordinate description of the integral positions entering the
exceptional-pair count in Halleck-Dubé, Lemma 16.21, pp. 159–160.
Write $L$ for the inertia fixed field, $K_L$ for the integral Levi subgroup
there, and $T(L)$ for the image of the pinned torus. A right factor in
$K_L$ does not change a representative's position in $M(L)/K_L$.

`LocalLevi.ToralModel.PoleTarget.projection` proves that

$$
(a u(s))^{-1} (b u(v))\in K_L
\quad\Longrightarrow\quad a^{-1}b\in K_L
\qquad(a,b\in T(L),\ s,v\in L).
$$

It suffices to compare $u(s)$ and $c u(v)$ for $c=a^{-1}b$.
Choose a stage containing the two parameters, then a covering splitting
stage realizing both the diagonalizer and $c$. The torus stabilizes the
target. Injectivity of the geometric Lie map carries this equality to the
stage, where the centralizer identifies the stage representative of $c$
with a torus point. The integral coset condition also holds there by
comparison of the upper points and the two integral subgroups with their
geometric images. `ToralPoleLine.projection` gives integrality at the
stage, which implies integrality over $L$.

For a system `P` of `PairPositions`, `P.PoleCoordinates` records the
integral Levi condition, root maps, a fixed integral lift at the selected
positive root and the geometric hypotheses of `PoleTarget`. Such choices
exist if the Levi is integral, the discriminant has order two and the
exceptional root value has valuation at least one. Indeed the chosen root
value agrees up to sign with the exceptional one, and the target belongs
to the geometric lattice by comparison with its unramified lattice.

`PoleCoordinates.mem_iff` describes the positions for class $c$ as the
$w$ with a decomposition $w=a u(s) k$, where $\nu(s)+1\geq 0$,
$a\in T(L)$, $k\in K_L$, satisfying
$w^{-1}\delta_c(\sigma)\sigma(w)\in K_L$ for every $\sigma$ over the
base field. Here $\delta_c$ is the position defect of the change of
representative. This follows by applying the unramified support theorem
to the lattice condition. For fixed $a$, `fibre` shows that two parameters
represent the same coset exactly when their difference is integral, by
the difference law and integrality criterion of the upper coordinate.
