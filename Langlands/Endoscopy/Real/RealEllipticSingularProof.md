# Diagram symmetry on the singular part of the type D Kostant section

`Langlands.Endoscopy.Real.realEllipticSingular` proves `RealEllipticSingularStatement`. For $m>0$, take the principal triple $(h,E,f)$ of `EllipticTriple.Principal` and write $Z=f+C$ with $[E,C]=0$. Singularity means that the matrix of $Z$ in the vector representation has determinant zero. The proof uses only the triple, the slice condition and this determinant hypothesis.

Write $g(i)$ for `grade i` and $\bar i$ for `i.swap`, which pairs axes of opposite grades. The diagram involution `EllipticKernel.flip` exchanges just the two grade-zero axes $a=\mathrm{inl}(\mathrm{none})$ and $b=\mathrm{inr}(\mathrm{none})$. Its negative line is spanned by $v=e_a-e_b$ (`difference`), and its fixed hyperplane consists of the vectors with $x_a=x_b$.

## Nonzero steps between adjacent grades

`Principal.support` and `lowering_support` use the brackets with $h$ to show that $E$ raises grade by one and $f$ lowers it by one. To prove that the steps are nonzero, `positive_step` sums the diagonal of $[E,f]=h$ over $S=\{i:g(i)\ge d\}$ for $1\le d\le m$. The terms with both indices in $S$ cancel on exchanging the indices. For $i\in S$ and $j\notin S$, the entry $E_{ji}$ vanishes. Hence

$$
\sum_{i\in S}2g(i)=\sum_{i\in S,\ j\notin S} E_{ij}f_{ji}.
$$

The left side is a positive integer viewed in $\mathbb C$, since $S$ contains the top axis. Some product on the right is nonzero, necessarily with $g(i)=d$ and $g(j)=d-1$. For $-m<d\le0$, `step` applies the result at $1-d$ and reflects the indices using skewness $X_{ij}=-X_{\bar j\bar i}$.

Each nonzero grade has just one axis. If the input grade is zero, the output row lies outside the middle plane, so diagram symmetry makes the two middle entries of that row equal. For a vector in the fixed hyperplane the two contributions are therefore equal. The lemma `detects` sums over the input grade and obtains its cardinality times one nonzero product whenever the vector has a nonzero coordinate there. This works for both $E$ and $f$, including when $m=1$.

## The image of the negative line and the kernel

Skewness gives $(Xv)_a=(Xv)_b$ for every Lie algebra element $X$. If $X$ also has diagram symmetry, then $Xv=0$ (`kills_difference`). In particular $Ev=fv=0$, so $E(Zv)=ECv=CEv=0$. The vector $Zv$ lies in the fixed hyperplane. A nonzero component below grade $m$ would be detected by the next raising step, contradicting $E(Zv)=0$. This proves `image_top`.

Assume $Zv\ne0$. By `Matrix.exists_mulVec_eq_zero_iff` there is a nonzero $w$ with $Zw=0$. The skew entry identity gives

$$
\sum_i (Zv)_{\bar i}w_i=(Zw)_a-(Zw)_b=0.
$$

Only the bottom axis can contribute, and its coefficient is nonzero. Thus the bottom coordinate of $w$ vanishes (`bottom_zero`). Set $t=(w_a-w_b)/2$ and $x=w-tv$. Then $x$ lies in the fixed hyperplane, still has zero bottom coordinate, and $Zx=-tZv$ vanishes below the top grade.

If $x\ne0$, choose its lowest occupied grade $d$. We have $d>-m$, so `detects` gives a nonzero entry of $fx$ in grade $d-1$. By `Principal.bound`, $C$ has no entries of negative grade difference. Thus $Cx$ vanishes in grade $d-1$, contradicting the support of $Zx$. This is `lowest`. It follows that $w=tv$, and $0=Zw=tZv$ forces $t=0$, contrary to $w\ne0$. Consequently $Zv=0$ (`singular_kills`).

Finally $Zv=0$ makes the two middle columns equal. Since the diagram permutation commutes with $i\mapsto\bar i$, skewness gives the same invariance in the row index. `diagram_of_kills` combines the two equalities to prove the simultaneous row and column symmetry.
