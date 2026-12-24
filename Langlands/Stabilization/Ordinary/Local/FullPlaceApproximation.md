# Approximation of tensor norms at one place

The choice of regular points in the proof of Arthur, *A stable trace
formula III*, §8, Lemma 8.1, pp. 122–123, motivates an approximation
step for tori. A regularity condition open at a chosen completion and
met by a local norm can be met there by a global norm.

In `FullPlaceApproximationStatement`, let $E/F$ be Galois with group $G$,
let $P$ be a finite place of $F$ with a unique place $w$ of $E$ above it,
and take the identification of the integral $G$-module $M$ with
$E_w^\times$ in `FullPlace`. Take another integral $G$-module $D$ and
an additive identification $t:(M\otimes D)^G\simeq T$ with a topological
abelian group. Assume for each $d\in D$ that the norm of $x\otimes d$
in these coordinates is continuous in $x\in E_w^\times$.

Then every norm from $M\otimes D$, read in $T$, lies in the closure of
the image of

$$E^\times\otimes D\xrightarrow{N}(E^\times\otimes D)^G
\xrightarrow{\mathrm{principal}}(J_E\otimes D)^G
\xrightarrow{\mathrm{readAt}_P} T.$$

Here $J_E$ is the idèle group and $N$ is the sum over $G$. This follows
from the density of $E^\times$ in $E_w^\times$ on pure tensors and
additivity for general tensors. The approximation concerns one place
and imposes no boundedness condition at other places.
