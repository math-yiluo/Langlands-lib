# Proof of the special unitary open-cell formula

`Langlands.Endoscopy.SU21.bruhat` proves [BruhatStatement](Bruhat.md) for a
separable quadratic extension $E/F$ with $E$ of characteristic zero. Write
$\bar x$ for the nontrivial automorphism and $E_0$ for the trace-zero line.
We use the [centered coordinates](Coordinates.md) in the group preserving
$J=\operatorname{antidiag}(1,-1,1)$. In particular $w^{-1}$ has matrix $J$.

The formulas come from Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §2.7, proof of Proposition 2.7.4, printed p. 61
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
For the conjugations see also `2410.13504.tex`, lines 4320–4367 in
`agikms-2410-13504-v3`. The calculation here concerns the group identity
and the pointwise changes of variables. It uses no measure or convergence
assumptions.

## The two unipotent factors

Let $x\in E^\times$ and $y\in E_0$. Then $a=x\bar x/2+y$ is nonzero
by `pivot_ne_zero`. Since $\bar y=-y$, we have
$\bar a=x\bar x/2-y$ and $a+\bar a=x\bar x$. To exhibit the upper
factor, choose
\[
 b=-x\bar a/a,\qquad c=-y.
\]
Then $\bar b=-\bar x a/\bar a$, so $b\bar b=x\bar x$ and the upper
right entry of $n(b,c)$ is $b\bar b/2+c=\bar a$. In `upper_factor`,
`diagonal_val` and `n_entries` now give
\[
 B=m(1/\bar a)n(b,c)=
 \begin{pmatrix}1/\bar a&-x/a&1\\0&\bar a/a&-\bar x\\0&0&a\end{pmatrix}.
\]

On the right, $Y=-y/(a\bar a)$ changes sign under conjugation since the
denominator is fixed. Thus $(Y-\bar Y)/2=Y$, which proves that the
`skewPart` in the statement has exactly the specified value. The lemma
`right_pivot` computes the upper right entry of $n(-x/a,Y)$ as
\[
 \frac{x\bar x/2-y}{a\bar a}=\frac{\bar a}{a\bar a}=\frac1a.
\]

## The group identity

By `SU3Root.oppositeEmbedding_val`, the matrix of
$w^{-1}n(x,y)w^{-1}$ is lower unipotent. The lemma `lower_eq_product`
checks the equality entry by entry, writing $u=\bar x$ and $d=\bar a$.
Indeed,
\[
 B J \begin{pmatrix}1&-x/a&1/a\\0&1&-u/d\\0&0&1\end{pmatrix}
 =\begin{pmatrix}
  1&0&(a+d-xu)/(ad)\\
  -u&(xu-d)/a&0\\
  a&-x&1
 \end{pmatrix}
 =\begin{pmatrix}1&0&0\\-u&1&0\\a&-x&1\end{pmatrix}.
\]
The two simplifications use the parameter equation $a+d=xu$ after
clearing the nonzero denominators. In `factorization`, extensionality
for the subgroup and for invertible matrices lifts this computation to
$w^{-1}n(x,y)w^{-1}=B w^{-1}n(-x/a,Y)$ in the group.

## The substitutions

Write $S(t,y)=t\bar t y/2$ and $z=1+y$. Since $z+\bar z=2$, the element
$z$ is a unit. After scaling the central variable and replacing the outer
variable by $X=-2/\overline{xz}$, the new pivot is
\[
 A=X\bar X/2+S(X,y)=X\bar X z/2.
\]
The proof `substitutions` cancels $xz$ to get $\bar X xz=-2$. Hence
$xA=-X$, giving $-X/A=x$. Conjugating the same identity gives
$\bar x\bar A=-\bar X$, whence
\[
 \bar A\,\frac{x\bar x z}{2}=-\frac{\bar X xz}{2}=1.
\]
This proves the torus identity $1/\bar A=x\bar x z/2$ as an equality
of units. Finally, inserting $X=-xA$ into the scaled central variable
gives $S(X,y)=A\bar A\,S(x,y)$. Dividing by the nonzero $A\bar A$
and retaining the minus sign yields $-S(X,y)/(A\bar A)=-S(x,y)$.
