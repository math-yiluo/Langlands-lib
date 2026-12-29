# Homotheties of Lie tests and local orbital measures

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VI.5.7, p. 700, describe the pullback of tests that implements a rational change of the toral map. `NonstandardHomothetyStatement` computes the effect at a single place before any factors cancel between places.

Fix a place $v$ of a number field, a pinned group as in `Local.LocalPin`, and $a\in F_v^\times$. On the space `Local.tests` the map

$$
  e_a f(X)=f(a^{-1}X)
$$

is a complex linear automorphism. Given an `Orbit` $O$ at $Y$ with ambient Haar measure $dg$ and a positive real number $r$, there exists an `Orbit` $P$ at $aY$ with the same ambient measure. Its additive measure on the Lie centralizer is $r$ times the original one, transported by the equality of the two centralizer submodules. For every test $f$,

$$
 P.\mathrm{value}(e_a f) = |a^d|_v^{1/2}r^{-1} O.\mathrm{value}(f),
 \qquad d=\dim_{F_v}(\mathfrak g/\ker(\operatorname{ad}Y)).
$$

`dilationFactor` is this scalar in $\mathbb C$. The construction leaves $r$ free so that a further comparison can impose a specific normalization of Lie measures. The assertion uses the total integral in `Orbit.value`. It neither requires regularity nor supplies a convergence theorem.
