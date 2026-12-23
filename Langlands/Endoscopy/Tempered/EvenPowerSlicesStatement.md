# Regular orbital slices in even orthogonal type

`Langlands.Endoscopy.EvenOrthogonal.EvenPowerSlicesStatement` specializes
the transverse slice calculation to the rational even orthogonal model in
the regular orbit comparison of [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189.

Let $F$ be a nonarchimedean local field of characteristic zero with a
complete nontrivial ultrametric norm. Write $G$ for the determinant-one
isometries of $H^m\perp\langle2,-2d\rangle$ with $d\in F^\times$, and
$Y$ for their Lie algebra with the entrywise supremum norm. Use the
invariants $\chi$ of `evenInvariant` indexed by $J=\{*\}\sqcup\{0,\dots,m-1\}$.

There is a family of linear maps $C_x:F^J\to Y$ with
$$
d\chi_x(y)_j=a_j\operatorname{tr}(C_x(e_j)y),\qquad a_*=1,\quad a_i=2i+2,
$$
where the derivative is strict. At every nilpotent $x$ with $x^{2m}\ne0$
the map $C_x$ is injective with image the Lie centralizer of $x$.

Fix Borel Haar measures on $G$ and $F^J$, a chart $e$ around zero taking
zero to the identity and given by the matrix exponential on its source,
and $s\in F^\times$ with $\lVert s\rVert<1$. Consider a character germ $D$
with regular dimension $2m(m+1)$, terms $N_r$ at points $x_r$, and a
nonempty orbit row $A$ at points $X_j$. Assume the following.

* Each $x_r$ is nilpotent with $x_r^{2m}\ne0$ and its term gives the
  regular distribution of $D$ at $r$. The orbits are distinct within each
  of the two families.
* The orbits of the $X_j$ constitute one entire fiber of $\chi$.
* With the fixed measures, chart $e$ and frames $C_{x_r}, C_{X_j}$,
  the terms have `FrameMass` constants $c_r\ne0$ and $a'_j$, respectively.
* If $x_r$ lies in the closure of the union of the orbits of $s^{2n}X_j$
  for $n\ge0$, the weight of term $j$ equals $\Delta_r a'_j/c_r$.

Then `OrbitRow.RegularSlices` holds for $A,D,s,\Delta$. Each regular term
has an isolating compact open patch of nonzero mass. Eventually exactly
one dilated row orbit meets the patch, with the normalized slice volume
and weight specified by `RegularSlices`.
