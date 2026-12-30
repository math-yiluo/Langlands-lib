# Relative position on the four torus covers

`FourCoversStatement` gives the comparison in Kaletha, *Covers of
reductive groups and functoriality*, arXiv:2209.14357v2, Construction
3.3.1, pp. 53–54, in the finite torus model at a common gauge. It starts
with the two torus maps and the map between their targets, after the
dual torus embeddings have been aligned. It allows any four cocycles
with the stated data. In the application $t_G,t_H$ are the root
cocycles at that gauge and $a_G,a_H$ are the two twists on the torus.
The maps between groups in this statement are on the dual side.

Let $g,h$ be the maps over $W$ with source labels $a_G t_G,a_H t_H$,
respectively. Write $f=l\circ h$, where $l$ preserves projection and
identifies the chosen dual torus maps. Assume that $j_G$ is a topological
embedding and that its centralizer in the kernel of projection lies in
its image. There is a unique topological group isomorphism $e$ of the
second source onto the first such that $f=g\circ e$. Each pair of
conjugates by $j_G(a),j_G(b)$ has a unique section ratio in the sense
of `HasSectionRatio`, with parameter label

$$t=(t_G/t_H)/(a_H/a_G).$$

The ratio $k$ of the original sections gives the formula
$e(z,w)=(z k(w),w)$. Existence at $a=b=1$ is included in the assertion
for all conjugates.

Fix the ordinary torus correspondence, bounded lifting and the finite
cover correspondence `TorusCoverAt`. Take kernel maps $r_G,r_H,x_G,x_H$
representing $t_G,t_H,a_G,a_H$ at a common positive degree. Put
$r=r_G/r_H$ and $x=x_H/x_G$. `IsTorusDifference` describes the open
quotient with diagonal kernel that carries the simultaneous lift from
the pseudo-universal cover to the specified lift in the ratio cover.
There are unique such maps forming $r$, $x$, and finally $r/x$.
The last label represents $t$. On the four kernels in the order
$G,H,x_G,x_H$ the resulting signs are $+,-,+,-$.

`HasQuotientCharacter` includes the last quotient and the covering map
property of the extension for $r/x$. It gives a unique continuous
genuine character on this extension with the finite parameter evaluation
for every one of the section ratios above. Its pullback to the fiber
product for $r,x$ has the corresponding `HasRelativeParameter` values,
including the opposite kernel actions. The statement concerns fixed
maps at a common gauge and degree. It does not construct those maps or
assert compatibility between different gauges.
