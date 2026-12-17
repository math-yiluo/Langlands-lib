# Support under a simple reflection in type D

`Langlands.Endoscopy.Real.realEllipticFiltration` proves
`RealEllipticFiltrationStatement`. For a lower unipotent isometry $A$ with
zero entry at the chosen negative simple coordinate, every nonzero entry of
$A-1$ still has row grade strictly below column grade after the reflection.
This supplies the support hypothesis of `EllipticFiltration.Monomial.conjugate`
in the [matrix calculation for the negative Kostant section](RealEllipticFiltrationStatement.md).

## How the grades change

Write $d$ for `grade`, $x^*$ for `x.swap`, and $r,c$ for `row a` and `col a`.
By `gap` and the height-one hypothesis, $d(c)=d(r)+1$. Set $t=d(r)$.
The column is indexed by `some` of an element of `Fin m`, so `col_pos` gives
$d(c)>0$ and hence $t\ge 0$.

The two transpositions in $s=$ `switch a` are disjoint. An axis differs from
its opposite, and $r=c^*$ or $c=r^*$ would make the grade difference even
by `grade_swap`. The lemma `switch_cases` computes the four images.

| Axis $x$ | $s(x)$ | $d(x)$ | $d(s(x))$ |
| --- | --- | --- | --- |
| $r$ | $c$ | $t$ | $t+1$ |
| $c$ | $r$ | $t+1$ | $t$ |
| $r^*$ | $c^*$ | $-t$ | $-t-1$ |
| $c^*$ | $r^*$ | $-t-1$ | $-t$ |

Every other axis is fixed and has grade different from all four listed
grades. Indeed `grade_ne_of_away` checks from `EllipticWord.level` that an
axis distinct from both $x$ and $x^*$ cannot have grade $d(x)$. This covers
the repeated grade zero as well, since the two middle axes are opposites.

## Where strict order could fail

`exceptional_pairs` applies `switch_cases` to both indices of a pair with
$d(i)<d(j)$ and $d(s(j))\le d(s(i))$. A fixed index is impossible because
the other grade changes by at most one and cannot land on the fixed grade.
For $t>0$ the two transpositions act on disjoint intervals of grades, so only
$(r,c)$ and $(c^*,r^*)$ reverse order. For $t=0$ the intervals meet at zero.
The additional pair $(c^*,c)$ goes from grades $(-1,1)$ to $(0,0)$.
Lean checks these comparisons by integer arithmetic.

Now $(A-1)_{ij}\ne 0$ implies $d(i)<d(j)$ by `Lower`. In particular $i\ne j$,
so $A_{ij}\ne 0$. Each exceptional pair contradicts this. The hypothesis
kills $A_{rc}$ and `Isometry.mirror_zero` kills $A_{c^*r^*}$ across the same
unit gap. In the remaining case $d(r)=0$ and $d(c)=1$, so
`Isometry.opposite_zero` gives $A_{c^*c}=0$ from the self-pairing of column
$c$. This proves the strict inequality for every entry in the support.
