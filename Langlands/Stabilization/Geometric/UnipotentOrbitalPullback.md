# Pullback of measured rational unipotent rows

`UnipotentOrbitalPullbackStatement` describes the dual of the normalized
parabolic average on a finite family of measured orbits. It is a derived
step in comparing this average with the induction pairing of Arthur,
*A stable trace formula I. General expansions*, §1 (1.4), (1.7) and §2,
pp. 30–34. The choice of quotient measures is part of the data.

Assume the radical scale test, adjoint measures, radical detection and
support, conjugacy measure, orbital measure expansion, parabolic conjugacy
measure and interpolation statements. Fix a Levi induction $I$, finite
unipotent series $P$ in the target and $Q$ in the Levi and integration
data $D$. Assume the radical cells statement, unipotent representatives
in the target, smooth approximation in the Levi and smoothness and compact
support modulo the centre for every Levi test.

Write $O_b$ for the target orbital integral with the measure of $P$ and
$V_y$ for the source orbital integral with the measure of $Q$, evaluated
on the normalized average `D.value` in the component of $y$. There is a
nonnegative real matrix $a$ such that for every test $f$,
$$
 V_y(f)=\sum_b a_{yb} O_b(f).
$$
This expansion determines $a$ even among complex matrices. Each row has
a nonzero entry. It vanishes outside the labels of the corresponding
target component. On that component the entry at the label of a class
$d$ is nonzero precisely when the induced parabolic measure gives nonzero
mass to the conjugacy class of the height point representing $d$.

For each identity part $p$ there is a unique linear map $L$ from complex
weights on the source labels to the distribution space $D_G.U(p)$ of
that part with the following properties. For weights $w$ we have
$$
 (Lw)(f)=\sum_y w_y V_y(f),\qquad
 [Lw]_e=\sum_y w_y\sum_b a_{yb}\,P.P.\mathrm{coord}((p,e),b).
$$
Here the coordinates include the target measure ratios. For nonnegative
real weights, $Lw=0$ if and only if $w=0$. Whenever a linear map $C$ on
tests represents the normalized average on all components, $(Lw)(f)$
equals the sum of the measured source orbital integrals of $Cf$ weighted
by $w$.

This construction uses the measured average directly. It does not assert
that a representing map exists, or identify the result with the prescribed
induction matrix of $I$.
