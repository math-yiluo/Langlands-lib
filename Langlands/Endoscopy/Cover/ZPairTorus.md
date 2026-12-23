# The prime comparison on the torus of a z-pair

`ZPairTorusStatement` gives a toral implication in the proof of Kaletha,
*Covers of reductive groups and functoriality*, Proposition 4.5.1 and
Remark 4.5.2 (arXiv:2209.14357v2, pp. 65–68). The central character uses
the section projection in Kottwitz–Shelstad, *Foundations of twisted
endoscopy*, §2.2, printed p. 23.

Take a matrix realization of a z-pair with closed target dual group, the
compatible Galois action and a continuous pinning-compatible section $e$
with central factor set $t$. The statement produces the cochain $u_1$ on
the new dual centre for which $\xi(e(w))=\operatorname{new}(u_1(w)^{-1})s(w)$.
One such cochain works simultaneously for the following diagrams.

* The auxiliary torus projects to the common torus by an extension $P$ of
  point groups $S_1\to S$ with kernel $Z_1(F)$. Write $f:N\to M$ for the
  corresponding map on lattices, $g:M\to\pi_1(H)$ and $l:N\to\pi_1(H_1)$
  for the maps to the fundamental groups. Require the square to commute,
  and $fi=0$, $li=\mathrm{inclusion}$ on the lattice map $i$ from $Z_1$.
* The ordinary torus correspondences are natural along the projection
  and on the central kernel. Assume bounded cochain lifting on both tori
  and `TorusCoverAt` on the base. Let $R,X$ be the finite pushouts for
  labels $t_R$ and $t_X=g^*t$ of the same degree. The root cover in the
  double-cover comparison has degree two.

`TorusComparisonAt` gives the pulled cochain $l^*u_1$ for $f^*t_X$ and its
unique genuine character $\mu$ on $X\times_S S_1$. Given a cochain $r$
for $t_R$ and a relative cochain $k$ for $t_R/t_X$, it gives their unique
characters $\chi$ and $I$, and an ordinary cocycle
$$z=f^*k\cdot l^*u_1/f^*r.$$
The ordinary character $J(z)$ and the comparing character $\mu$ restrict
on $Z_1(F)$ to the inverse of `ξ.lambdaH Q .prime`. For every genuine
pinning pairing and scalar normalization, `IsToralComparison` identifies
the factor formed with $\chi J(z)$ with the one formed with $I$ times
$\mu$, on all compatible lifts. This derives the character identity used
for descent from the parameter laws. The named projection, torus, evaluation,
correction and descent statements occur as premises.

This calculation takes the lattice diagram, $r$, $k$ and the pinning pairing
as inputs. It does not construct them from root data, identify $J(z)$ with a
particular classical matrix computation or extend $\mu$ to the whole
reductive group.
