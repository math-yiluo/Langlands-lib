# Incidence at the pinned nilpotent in the classical matrix models

`Langlands.Endoscopy.Tempered.PinnedIncidenceStatement` is a derived
criterion for locating the distinguished regular orbit in the comparison
of [AGIKMS, Appendix D.4](https://arxiv.org/abs/2410.13504v3), pp. 188–189.
The field $F$ is a nonarchimedean local field of characteristic zero.
The even model takes its complete ultrametric norm as data and the
unitary model uses `LocalGalois.localNormedField`.

Take a nonzero $s$ of norm less than one and any Lie algebra element $X$.
For the indicated $G$ and $x$ the criterion concerns the condition
$$
x\in\overline{\{s^{2k}(g^{-1}\cdot X):k\in\mathbb N,\ g\in G\}},
$$
where $G$ acts by conjugation.

* For the even special orthogonal group `evenPoints m d`, take
  $x=\tfrac12\,\mathrm{shift}(m,F)$ using `EvenShift.shift`. Incidence holds
  exactly when some $G$-conjugate of $X$ agrees with $x$ at every entry
  $ij$ with `level j < level i`. Both coordinates of the binary middle
  plane have level $m$.
* For the quasi-split unitary group of size $n+1$ for the quadratic
  extension defined by a nonsquare unit $a\in F^\times$, take
  `UnitaryRegular.opposite` for $x$. Incidence holds exactly when some
  $G$-conjugate of $X$ agrees with $x$ below the diagonal. These entries
  are one immediately below the diagonal and zero farther down.

The statement imposes no separability or regularity hypothesis on $X$.
