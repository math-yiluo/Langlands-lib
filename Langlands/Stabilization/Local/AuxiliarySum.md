# The auxiliary sum on an orbital class

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.3.5 (1), p. 1164, evaluate the class $x=\epsilon_{\tilde M}(f)$ on the
endoscopic side. In the nonarchimedean case that class is defined for $f$
vanishing near the exceptional elements. The construction of the class and
that restriction belong to the local epsilon map of Chapters VIII–IX.
Here the calculation starts with any $x\in I(\tilde M,\omega)$, so that it
also applies to the constant term used on the right of key hypothesis 1.

For `A : LocalMatching M Y`, take an auxiliary regular lift $p=\delta_1$
whose projection is strongly regular for the norm data. For a transversal
$R$ of the rational conjugacy classes of its matches, `auxiliarySum A p R`
is the linear form

$$
 x\longmapsto\sum_{\gamma\in R}\Delta_{M'}(\delta_1,\gamma)
 [\operatorname{Cent}_M(\gamma,F):\operatorname{Cent}_M^0(\gamma,F)]^{-1}
 I^{\tilde M}(\gamma,\omega,x).
$$

The integral uses the neutral centralizer. The index is `M.D.index` and
`M.tests.eval` evaluates the orbital class. `auxiliaryValue` uses the
consistent choice of representatives from the matching data. This
calculation works for any such matching data, in particular for an elliptic
datum of a proper Levi as in X.3.5.

`AuxiliarySumStatement` consists of the following two assertions over
nonarchimedean local fields of characteristic zero.

* `AuxiliaryCovariance` gives independence of $R$. Translating the lift by
  $c$ in the auxiliary central torus and taking a geometric conjugate
  multiplies the form by $\chi(c)^{-1}$. For paired lifts under a normalized
  change of auxiliary data the multiplier is the transition weight. Thus
  any equality between one evaluation and a scalar times another holds for
  one chart if and only if it holds for the other.
* `AuxiliaryEvaluation` uses `DescentLaws` and individual existence of
  matches (`ExistsMatches`) from local simultaneous transfer in Endoscopy
  (I.4.11). Evaluation of the transfer is the displayed sum multiplied by
  `twistRoot`, the factor $d(\theta^*)^{1/2}$ of vol. 1, I.4.9 (4),
  pp. 91–92. X.3.5 (1) omits this factor. Each evaluation of the displayed
  sum is locally constant in $p$. If the evaluation on $x$ is pointwise
  $s(p)$ times the one on `L.constant laws f`, then $s$ is locally constant
  on the subspace where the latter evaluation is nonzero.

The last claim recovers the scalar by division on that subspace. Existence
of a common scalar for all admissible tests, and its behavior where these
particular constant terms vanish, require further arguments in X.3.5 and X.7.
