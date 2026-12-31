# Correspondence and closure on the semisimple locus

`DiagramClosureStatement` expresses Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.1.10,
lemma (ii), pp. 14–15, in rational charts. Let $G,H$ be connected
reductive groups over a complete nontrivially normed field $F$ of
characteristic zero. This includes the local fields of the lemma.
Use a source twist of finite geometric outer order and a geometric
norm chart satisfying Weyl compatibility and the Galois square. Its
map on tori restricts to the given centre map, which induces the
endoscopic space $S$.

Equip the fixed points of $S$ with rational actions restricting the
geometric ones. Each rational origin $\delta$ determines a unique
algebraic target twist $\beta$ as in `EndoscopicSpace.AtPoint`. The
point with coordinate $b\in H(F)$ is $b\delta$. For semisimple $b$
with respect to $\beta$ and semisimple $p\in G(F)$ with respect to the
source twist, the assertion is

$$
\operatorname{Diagram}(b\delta,p)\quad\Longleftrightarrow\quad
(b,p)\in \overline{\{(h,g)\in H(F)\times G(F)\mid(h\delta,g)\in D\}}.
$$

Here `SpaceNorm.D` uses geometric matching with strongly regular
source. A `SpaceNorm.Diagram` requires a simultaneous geometric
realization whose transported torus graph descends to $F$. The closure
uses the product of the rational point topologies. The criterion holds
in every left chart, without requiring a distinguished rational origin.
The field generality comes from semisimple descent over complete fields
and separation of the finitely many possible ratios of torus parameters.
