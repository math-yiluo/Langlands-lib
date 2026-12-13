# Compatible neighborhoods for association

`RegularSlice.association_of_unitary_conjugate` proves the represented-norm
case of the small-support assertion of Clozel, *Représentations galoisiennes
associées aux représentations automorphes autoduales de GL(n)*,
Publ. Math. IHÉS 73 (1991), Lemme 4.10 on p. 128. It uses only a continuous
involution on units arising from the algebra involution, regularity and a
unitary conjugate of the norm, with the stated local field, topology and
measure hypotheses.

Write $G=\mathrm{GL}_n(E)$, $U=G^\theta$, $N(x)=x\theta(x)$ and
$T_g(x)=g^{-1}x\theta(g)$. Choose $y$ with $y^{-1}N(x_0)y\in U$.
Put $\delta=T_y(x_0)$ and $a=N(\delta)=y^{-1}N(x_0)y$. Its characteristic
coefficients are unchanged, so $a$ is regular semisimple. Take the section
$t(b)$ of `perturb` at $a$ and put

$$
 r(b)=a t(b)^2,\qquad s(b)=T_{y^{-1}}(\delta t(b)).
$$

Choose a compact open subgroup $K$ of $G$ by van Dantzig's theorem. Its
preimage $L$ under $U\to G$, $l\mapsto yly^{-1}$, is open and compact
since this map is a closed embedding. Indeed $U$ is the closed equalizer of
the identity and $\theta$.

* `unitary_window` first works near $a$ in $U$. For $b=b(u)$ the
  coefficients of $u$, `near_unitary` gives $t(b)\in U$ and a conjugator
  in $L$ taking $r(b)$ to $u$. Then $y^{-1}N(s(b))y=r(b)$, and $s$ is
  continuous at $b$. These properties persist under conjugation by $L$
  because the coefficients are unchanged. `saturate` takes a compact
  open neighborhood inside this set and forms the union $W$ of its
  $L$-conjugates. It is open as a union of open sets and compact as a
  continuous image of a compact product.
* `twisted_window` works near $x_0$ in $G$. For $b=b(N(x))$, apply
  `near_twisted` to $T_y(x)$ near $\delta$. It gives $t(b)\in U$ and
  $T_g(\delta t(b))=T_y(x)$ with $g\to1$. Thus $r(b)$ belongs to $W$
  locally and is conjugate to $N(x)$. Also $x=T_{ygy^{-1}}(s(b))$,
  with $ygy^{-1}\in K$ locally.

Take an open neighborhood of $x_0$ satisfying these last conclusions.
It depends on the initial data alone. Every test supported there meets
the hypotheses of `transfer` in `HarrisClozelMatchingMass` for the same
$W,K,L,y,s$.
