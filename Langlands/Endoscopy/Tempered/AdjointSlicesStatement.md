# Regular slices for an adjoint action

`Langlands.Endoscopy.Tempered.AdjointSlicesStatement` is a derived criterion
for the regular orbital comparison used in [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189. It isolates the local geometric part of that
comparison for a given row of orbits and compatible quotient measures.

Work over a characteristic-zero nonarchimedean local field $F$ with a
complete ultrametric field norm. A locally compact totally disconnected
Hausdorff group $G$ with Borel Haar measure acts continuously on $Y$,
commuting with scalars. The spaces $Y,B$ and the normed algebra $R$ are
finite-dimensional and complete over $F$. Assume $Y$ locally compact
and totally disconnected. Fix a Borel additive Haar measure $db$ on $B$.
Via a linear topological embedding $i:Y\to R$ and a faithful monoid map
$\rho:G\to R$, the action is conjugation. A chart $e$ at zero takes zero
to one and satisfies $\rho(e(z))=\exp(i(z))$ on its source.

Write $x_r$ for the points of the orbital terms giving the regular
distributions of a character germ $D$, and $X_j$ for those in a finite
row $A$. In each list distinct indices give distinct orbits. Fix
$s\in F^\times$ and suppose $s^2(t_r\cdot x_r)=x_r$ for some $t_r\in G$.
Assume the following data and identities.

* A $G$-invariant map $\chi:Y\to B$ has fibers carried into fibers by
  multiplication by $s^2$. All $x_r$ have invariant $\chi(0)$. At step $n$
  all $s^{2n}X_j$ have the same invariant $b_n\to\chi(0)$, and eventually
  their orbits cover its entire fiber. The strict derivative of $\chi$ at
  each $x_r$ is onto, with kernel contained in the image of the continuous
  linear endomorphism of $Y$ represented by $[i(x_r),i(-)]$.
* Linear maps $C_w:B\to Y$ depend continuously in operator norm at each
  $x_r$, are injective there and have image the centralizer of $w$ in $Y$
  for nearby $w$. For $y=s^{2n}(g^{-1}\cdot X_j)$ one has
  $g\cdot C_y(v)=C_{X_j}(L_n v)$, with linear automorphisms $L_n$ of
  determinant $(s^{D.\mathrm{dim}})^n$. For every zero neighborhood $V$
  there is a zero neighborhood $W$ with $L_n(W)\subseteq V$ eventually.
* In the coordinates $e\circ C$, compatible stabilizer measures have
  `FrameMass` densities $c_r\ne0$ and $a_j$ relative to $db$ at $x_r$ and
  $X_j$. If $x_r$ lies in the closure of the set of all $s^{2n}(g^{-1}\cdot X_j)$,
  the weight of term $j$ equals $\Delta_r(a_j/c_r)$.

Then `A.RegularSlices D s Δ` holds. Each $r$ has a compact open patch
isolating it among the regular terms with nonzero mass $m$. For one $j$
of weight $\Delta_r u$, eventually the quotient volume of the dilated
term on this patch times $u(\mathrm{dilationRadius}(s)^{D.\mathrm{dim}})^n$
is $m$, and every other dilated orbit in the row misses the patch.
The criterion assumes the incidence weight identity and the local Haar
densities explicitly.
