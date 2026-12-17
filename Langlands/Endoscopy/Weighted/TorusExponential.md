# The exponential radius for a local torus

`TorusExponentialStatement` formulates the character tests and strict
bounds of Waldspurger, *L’endoscopie tordue n’est pas si tordue, intégrales
orbitales*, §4.3 (2) and Appendix B, Lemma B, manuscript pp. 48 and 77–78.
They apply to the torus in the description of topological nilpotence in
*À propos du lemme fondamental pondéré tordu*, §4.1, p. 141.

Let $F$ be a characteristic-zero nonarchimedean local field, $p$ its residue
characteristic and $T$ a torus split by a finite extension $E/F$. The complete
ultrametric norm on $E$ makes $F\to E$ continuous. For each character $\chi$
of $T_E$, `torusValue E T χ g` evaluates $\chi$ at the base change of
$g\in T(F)$. For $X\in\operatorname{Lie}(T)(F)$, `torusDifferential E T χ X`
is the coefficient of $\epsilon$ in the value of $\chi$ on the corresponding
point over $E[\epsilon]/(\epsilon^2)$.

Assume `WaldspurgerGroupBound F T.toGrp`. The statement includes $\|p\|<1$
and the following comparisons.

* The matrix power test on $X$ is equivalent to $\|d\chi(X)\|<1$ for all
  $\chi$. The $p$-power limit test on $g$ is equivalent to
  $\|\chi(g)-1\|<1$ for all $\chi$.
* In each case the quantity $z$ being tested, respectively $d\chi(X)$ or
  $\chi(g)-1$, satisfies $\|z\|^{p-1}<\|p\|$. This expresses the valuation
  threshold $v_{\mathbf Q_p}(z)>1/(p-1)$ without fixing a normalization
  of the norm. It uses the rank bound on $T$. No bound is placed on the
  ramification index of the chosen splitting field.
* For topologically nilpotent $X$, the graph of `IsLieExponential` is
  equivalent to the convergence of the scalar series
  $\sum_{n\ge0} d\chi(X)^n/n!$ to $\chi(g)$ for every $\chi$.

The last equivalence compares the matrix formulation with the character
identity in Lemma B (ii). In a weight basis over $E$ the matrix series
is diagonal with precisely the scalar series for those weights. Every
character occurs after extension of scalars in some rational representation,
for example by restricting scalars on its one-dimensional representation.
This file states these comparisons and bounds without proofs.
