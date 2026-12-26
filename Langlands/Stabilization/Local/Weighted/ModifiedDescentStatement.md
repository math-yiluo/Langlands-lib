# Descent and the rate of convergence of the modified sum

`ModifiedDescentLaws` formalizes the implication used in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5 (1)–(3), pp. 194–196, from the product of weights and
the Arthur bounds of II.1.2, pp. 185–189.

Fix the point with Jordan data, measures, continuous character,
Schwartz–Bruhat test $f$, root vectors $\rho$ and compatible face
data. Take $t$ near $1$ off the ambient root walls. Assume eventually
the pointwise `FaceExpansion`, integrability of every ambient density
and every lifted face density, and `Compatible` for all faces. Then
eventually the modified sum satisfies (2),

$$
 W(t)=\sum_{Q=LU_Q} c'_Q(t)\,
       \varphi^{L,\mathrm{Art}}(t,f_{Q,\omega}).
$$

For the limit, assume the nonzero restricted roots have nontrivial
characters, the centralizer roots have the specified indivisible
system, `HasArthurSums` holds, and the characters respect positive
multiples on the indivisible rays. Fix $s>0$ and a real function
$r(t)$ eventually nonnegative and tending to zero. Suppose that for
each face the error of its Arthur sum relative to its Arthur integral
is eventually at most $A_Q r(t)^s$ off that Levi's root walls, with
$A_Q>0$. Then the ambient filter is nontrivial and $W$ converges to

$$
 y=\sum_{Q=LU_Q} c'_Q(1)\, J^{L,\mathrm{Art}}_M
          (\gamma,\omega|_L,f_{Q,\omega}).
$$

Here $c'_Q(1)$ uses `multiplicityBase`, retaining the factors
$|n|_F$ on each ray. The value `modifiedJ` equals $y$, and
$\|y-W(t)\|\le A r(t)^s$ eventually for some $A>0$. Taking $r$
to be the distance function of (3) preserves the supplied exponent.
The assertion transfers a common exponent for the given data.
Existence of uniform Arthur estimates, the geometric compatibilities
and the pointwise weight expansion remain hypotheses.
