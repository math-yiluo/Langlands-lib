# The two constituents on a split unitary line

`SplitUnitaryStatement` isolates the split case of the multiplicity question in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
See Hypothesis C.0.1 on p. 164, Theorem C.1.1 on pp. 166–167,
Definition C.2.1 on p. 167 and Remark C.4.6 on pp. 176–177.
The statement is a conditional consequence of the laws below. The numerical
conclusion for a constituent differs from the last clause of the remark.

Write $[s]$ for the basis vector of a tempered member $s$ under the injection
$j$. Let $P$ be two copies of $(b,1)$, for the intended conjugate-self-dual
unitary supercuspidal line $b$. Assume [`UnitaryLine`](UnitaryLine.md) for
$P$ with $c=2$ and [`PairRestriction`](PairRestriction.md) for induction $A$
from every member. In particular, the Jacquet projection $F$ satisfies
$FA=AF+2$, each induction adds $P$ and preserves the generator values of the
inducing member, and the occurrence of a tempered member exhausts the
induction if the inducing parameter already contains $P$.

Take $r$ with $P\not\leq\phi_r$ and assume

$$A[r]=[x]+[y],\qquad x\ne y,\qquad [r]\leq F[x],\quad [r]\leq F[y].$$

These hypotheses express splitting in the positive cone and the two lower
bounds supplied by reciprocity for subrepresentations. A class identity
alone does not give the embeddings. To apply the calculation, the actual
induction, Jacquet module, packet laws and these hypotheses must be verified.

For $k=l+1$, the conclusion gives two distinct members $\sigma,\tau$ with
$A^k[r]=[\sigma]+[\tau]$. The predicate `SplitUnitaryBranch` for $x$ gives

$$
[\sigma]=A^l[x],\qquad \phi_\sigma=\phi_r+kP,\qquad
F^k[\sigma]=k!\,2^{k-1}[r],\qquad F^{k+1}[\sigma]=0.
$$

It also gives $k=\lfloor\mathrm{mult}_{\phi_\sigma}(b,1)/2\rfloor$ and
agreement of generator values with $x$ and $r$ on their respective supports.
The same conclusions hold for $y,\tau$. On the entire induction the formula is
$F^k A^k[r]=k!\,2^k[r]$. Thus the divided derivative of Definition C.2.1
has coefficient $2^{k-1}$ on either branch and $2^k$ on their sum. In
particular the coefficients for $k=1$ are one on each branch and two in total.
This file states the implication without proving existence of a split induction.
