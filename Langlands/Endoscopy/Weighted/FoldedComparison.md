# Comparing pinned products for an adjacent pair

Use the adjacent $A_2$ calculation in Kottwitz–Shelstad, *On splitting
invariants and sign conventions in endoscopic transfer*, §3.5 and
Appendix A, pp. 17–18, in the comparison of Waldspurger §5.4, pp. 154–155.
We compute inside a single $\mathrm{SL}_3$ block. The three cases are
the multipliable rows of the [neutral root table](DiagramNeutral.md).
The parameters $a,b$ below are arbitrary units.

Write $\lambda(t)=\operatorname{diag}(t,1,t^{-1})$ for `highest`,
$\beta^\vee$ for `secondCoroot`, $n$ for `longest` and $n_1$ for
`reflection`. With special data the product `special` evaluates the two
simple coroots and their sum all at $a$, giving $\lambda(a^2)$. Set
$D(b)=\operatorname{diag}(b,b^{-1})n_1$. Write $P$ for the
[pinned map](FoldedLift.md) and $C$ for `corner`, which acts in the
first and third coordinates. Entrywise multiplication proves that $C$
is a homomorphism and gives
$$n=\beta^\vee(-1)C(n_1),\qquad
n\lambda(t)=\lambda(t^{-1})n.$$
In characteristic zero the pinned diagonal has parameter $b^2$ and
`reflection_eq` gives $P(D(b))=\lambda(b^2/2)n$.

The following consequences use the signs $x$ on the coroot norm and $z$
on the root norm as in the table.

* For $(1,-1)$ the highest root occurs in the centralizer.
  `compare_corner` gives $\lambda(a^2)n=\lambda(a^2/b)\beta^\vee(-1)C(D(b))$.
* For $(1,1)$ the comparison without a residual lift is `compare_omitted`,
  $\lambda(a^2)n=\lambda(2(a/b)^2)P(D(b))$.
* For $(-1,1)$ the [residual lift](ResidualLift.md) on the doubled row
  equals $2$ for every choice of the denominator parameter $d$.
  With multiplicity $-1$, `compare_doubled` gives
  $$\lambda(a^2)\lambda(2)^{-1}n=
    \lambda(m)P(D(a/m))\lambda(m)^{-1}.$$
  Here $a$ is the root parameter and $m$ any unit in its field, both
  mapped to the matrix field. This follows by moving $\lambda(m)^{-1}$
  across $n$ and multiplying the diagonal terms. No square root of two
  is needed for this conjugation.
