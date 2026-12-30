# Hyperbolic planes containing prescribed Weil characters

Consider the block decomposition of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §1.5. To test a prescribed character in a packet table one can pair it with its conjugate dual. This construction specializes the parity convention of [ConjugateDuality](../Parameter/ConjugateDuality.md) to a plane, keeping the square of the conjugating lift.

Let $D=(c,d)$ be conjugation data on $W$ with continuous $c$, and let $\chi$ be a continuous complex character with relatively compact image in $\mathbf C^\times$. The one-dimensional Arthur representation `line` is the scalar twist of the trivial line. It is irreducible by dimension. Its `partner` character $w\mapsto\chi(c(w))^{-1}$ is also bounded by continuity of inversion. Their sum `plane` is diagonal with these two entries and both special linear factors act trivially.

`parity` gives sign $-1$ after extending conjugation trivially on the two special linear factors. For $u=\chi(d)$ the Gram matrix is
$$
 A=\begin{pmatrix}0&u\\-1&0\end{pmatrix}.
$$
Its determinant is $u$. Invariance follows entrywise from $\chi(c^2(w))=\chi(w)$ since $c^2$ is inner. The second relation $A^t=-A\operatorname{diag}(u,u^{-1})$ uses $c(d)=d$.

With ordinary conjugation the determinant of the representation is one, so `ordinary` gives the parameter test for $\mathrm{SO}_3$. For the quadratic subgroup of a topological group, conjugation by the chosen lift is continuous and `unitary` gives the parameter test for $\mathrm U_2$. In both cases a character may coincide with its partner.
