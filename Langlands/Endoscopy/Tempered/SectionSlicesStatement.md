# Regular orbital slices from local sections

`Langlands.Endoscopy.Tempered.SectionSlicesStatement` gives a sufficient
condition for `OrbitRow.RegularSlices`. It separates a local geometric and
measure calculation from the regular nilpotent comparison in
[AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4, p. 189.

Let $G$ be a topological group with Borel Haar measure $\mu$, acting
continuously on a locally compact, Hausdorff, totally disconnected module
$Y$ with the module topology over a nonarchimedean local field $F$. The
action commutes with scalars. Write $x_i$ for the points of an orbital row
$A$ and $z_r$ for the points of orbital terms $N_r$ giving the regular
distributions of a character germ $D$. Within each family assume distinct
indices give distinct orbits. Fix $s\in F^\times$, put $u_n=(s^2)^n$ and
$R=\operatorname{dilationRadius}(s)^{D.\mathrm{dim}}$. Let $\chi$ be an
invariant map, constant on the $z_r$ and, for each $n$, constant on the
$u_n x_i$.

For each $r$ suppose there are a compact open subgroup $K$, a function
$\eta$ from the invariant space to $Y$, an index $j$ and complex numbers
$a,c$ with $c\ne0$ satisfying the following conditions.

* $\eta(\chi(z_r))=z_r$ and all $y$ sufficiently close to $z_r$ belong to
  $K\cdot\eta(\chi(y))$.
* $\eta(\chi(u_n x_j))$ tends to $z_r$ and eventually equals
  $u_n(g^{-1}\cdot x_j)$ for some $g$ depending on $n$.
* The row weight at $j$ is $\Delta(r)a$. For $N_r$ the mass of the
  stabilizer in $K$ is $c$. For the term at $j$ the mass of the stabilizer
  in $gKg^{-1}$ is $aR^nc$ for the same eventual choice of $g$.
  `OrbitTerm.IntersectionMass` uses a left and right Haar measure on the
  stabilizer compatible with $\mu$ and the specified quotient measure.

Then there is a compact open test set isolating $N_r$ with nonzero orbital
integral $m$. Eventually among the dilated row orbits only the one at $j$
can meet this set, and its quotient volume multiplied by $aR^n$ equals $m$.
