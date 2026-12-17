# Reciprocal matrix entries at a simple wall in type D

`Langlands.Endoscopy.Real.realEllipticPinning` proves
[`RealEllipticPinningStatement`](RealEllipticPinningStatement.md), the matrix
identity used by `EllipticPinning.lower_entry` to recover the negative simple
coordinate from the positive pinning.

Write $r=\operatorname{row}(a)$, $c=\operatorname{col}(a)$, $d$ for the grade
and $s$ for `switch a`. Let $A-I$ strictly raise grade, let $Q$ be monomial
with permutation $s$, and suppose $B=AQA$ has $B-I$ strictly lowering grade.
We prove $B_{rc}A_{cr}=1$ by computing two entries of column $c$.

## The support of column $c$ of $QA$

By `gap` the height-one hypothesis gives $d(c)-d(r)=1$. The column axis
comes from an index $u$ in `Fin m`, so $d(c)=m-u>0$. Thus $d(r)\ge 0$.
By `grade_swap` the axes opposite to $r,c$ have nonpositive grades.
The local lemma `wall` therefore reduces $s$ on every axis of grade at least
$d(c)$ to the transposition of $r$ and $c$. In particular $s(c)=r$ and $s$
fixes every axis of grade strictly above $d(c)$. This includes the case
$d(r)=0$, where both $r$ and its opposite have grade zero.

For $k\ne r$ with $d(k)\le d(c)$, write $k=s(j)$. Then $j\ne c$, and
$d(j)\le d(c)$ since a higher axis would be fixed. The raising condition on
$A-I$ gives $A_{jc}=0$. By `Monomial`, row $s(j)$ of $Q$ has its only
nonzero entry in column $j$. Expanding the matrix product gives
$(QA)_{kc}=Q_{s(j),j}A_{jc}=0$. This is `vanish`.

## The two entries of $B$

For $d(i)\le d(c)$ the local lemma `entry` gives
$$
 B_{ic}=\sum_k A_{ik}(QA)_{kc}=A_{ir}(QA)_{rc}.
$$
Indeed, `Raises.weak` kills $A_{ik}$ when $d(k)>d(c)$, and `vanish` kills
$(QA)_{kc}$ for all remaining $k\ne r$. Taking $i=r$ gives
$B_{rc}=(QA)_{rc}$ because $A_{rr}=1$. Taking $i=c$ and using
`Lower.diagonal` gives $A_{cr}(QA)_{rc}=B_{cc}=1$. Commutativity of complex
multiplication now gives the stated product.
