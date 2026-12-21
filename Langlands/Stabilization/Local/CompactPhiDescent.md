# Linear identities for compact weighted characters and maps

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.3(2), pp. 939–940, and VIII.1.4(1)–(4), pp. 941–943,
use the same contour argument for descent and conjugation. This module
isolates that implication for a finite identity with complex coefficients.

Fix one inducing family $D$, a test space $V$, an endomorphism $a$ of
$V$ and finitely many `DescentTerm`s $L_j$. Each term has the same
height lattice, affine torus and Haar probability as $D$, a symmetric
subsystem of roots, its own weighted character $J_j$ on $V$, a common
clearing denominator on the corresponding coroot rays, and deep shifts.
The input of $J_j$ already incorporates the test map to the smaller
ambient group. `DescentTerm.compact` uses the chamber weights obtained
by summing over the fibers of restriction.

`WeightedIdentity` requires, away from the zeros of all the denominators,

$$
 J_D(a f)(z,1)=\sum_j d_j J_j(f)(z,1).
$$

`CharacterDescentStatement` gives the resulting identity of compact
characters at every imaginary twist. `MapDescentStatement` concerns
linear maps $T,U_j$ from the compact tests to a common compact orbital
quotient. Assume that the induced traces separate that quotient, that
the traces of $T$ and $U_j$ are the respective compact characters, and
that the original identity holds at each inducing family. Then
$T\circ a=\sum_j d_j U_j$. `CompactPhiDescentStatement` is the
conjunction of these two assertions.

For VIII.1.4(1), $T$ is the constant term of the compact map to the
smaller Levi, $a$ is the identity, and $U_j$ uses the corresponding
parabolic constant term of the test followed by the compact map.
The inputs are weighted character descent with the $d$ factors
([81], Lemma 5.4(iv), cited on p. 939) and the trace identity for
induction. For (2), $a f=\omega(y)^{-1}f\circ\operatorname{ad}_y$,
all coefficients are one, and $U_j$ uses the test $f_{\tilde Q,y}$.
The input is the original weighted character formula cited on p. 942
([10], Lemma 6.2). These specializations require the indicated test maps
and representation-theoretic identities from the local twisted trace
formula. The module proves neither of the original character identities.
