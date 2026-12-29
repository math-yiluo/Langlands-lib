# The Weyl correction on the character map of a matrix norm

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.5, p. 9, relate the endoscopic Weyl action to the fixed Weyl
group and correct the Galois action on the torus inclusion by fixed Weyl
elements. `MatrixWeylStatement` gives reflection lifting and the pointwise
Galois identity on the character lattice in the coordinates of `MatrixNorm`.

Work over a field of characteristic zero with the two geometric pinnings,
a matrix chart, an endoscopic datum and a matrix norm. The representation
of the endoscopic dual must have image `D.dual` on complex points. Write
$f$ for the norm's character map. Each reflection $r$ of the endoscopic
root datum has an ambient Weyl lift $v$ satisfying $v f = f r$. The
permutation of roots induced by $v$ commutes with the pinned twist.

If $(g,w)$ in the endoscopic extension implements the pinned endoscopic
action for $\sigma=\rho(w)$, there is an ambient Weyl element $v$ with
the same commutation property and
$$
v\,\sigma_G^* f(\chi) = f(\sigma_H^*\chi)
$$
for every character $\chi$. For dense $\rho$ and such a lift over every
$w$, this identity holds with a suitable $v$ for each element of the
absolute Galois group. No coherence of the chosen lifts is assumed. The
conclusions do not specify a cocycle of corrections.
