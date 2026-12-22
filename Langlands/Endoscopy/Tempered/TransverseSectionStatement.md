# A section transverse to an adjoint orbit

`Langlands.Endoscopy.Tempered.TransverseSectionStatement` isolates the
local inverse function argument for `SectionSlicesStatement`, in the
regular orbital comparison of [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, p. 189.

Let $F$ be a complete nontrivially normed ultrametric field of characteristic
zero. Let $Y$ be a Banach space over $F$, embedded by a continuous linear
map $i$ in a Banach algebra $A$. A topological group $G$ acts on $Y$ by
conjugation through a monoid homomorphism $\rho:G\to A$. Suppose an open
partial homeomorphism $e:Y\to G$ sends zero to the identity, is defined
there, and satisfies $\rho(e(m))=\exp(i(m))$ on its source.

Fix $x\in Y$ and a continuous linear $d:Y\to Y$ with
$i(d(m))=[i(x),i(m)]$. Suppose $\chi:Y\to B$ is invariant, where $B$ is a
finite-dimensional Banach space over $F$. Require a strict derivative
$q$ at $x$ which is onto and has kernel contained in the image of $d$.

Then there is a function $\eta:B\to Y$, continuous at $\chi(x)$, taking
$\chi(x)$ to $x$, and satisfying $\chi(\eta(b))=b$ near $\chi(x)$.
For every identity neighborhood $K$ and all $y$ sufficiently close to
$x$ (depending on $K$), there is $k\in K$ with $k\cdot\eta(\chi(y))=y$.
