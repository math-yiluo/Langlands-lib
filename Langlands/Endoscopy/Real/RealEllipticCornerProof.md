# The extreme entry in the paired grading

`Langlands.Endoscopy.Real.realEllipticCorner` proves
[`RealEllipticCornerStatement`](RealEllipticCornerStatement.md), the matrix
identity used in the moment calculation for the real plane signs. Let $m>0$,
write $T$ for the matrix of the given skew Lie algebra element, and put
$u=(4m)^{-1}$. Write $d$ for the grade, $i^*$ for the axis paired with $i$,
and $a$ for `highest m`. Then $d(a)=m$ and $d(a^*)=-m$. By hypothesis $T$
lowers grade by at most one and its designated negative simple entries are $u$.

## Descent to the middle plane

`descending_entry` proves by induction that for $0\le n\le m$,

$$
 d(i)=m-n \quad\Longrightarrow\quad (T^n)_{i,a}=u^n.
$$

At $n=0$, `EllipticPosition.grade_eq` identifies $i$ with $a$. For the step
to $n+1\le m$, take $d(i)=m-n-1$ and expand $T T^n$ at $(i,a)$. If the
intermediate axis $k$ has grade below $m-n$, `EllipticCorner.bounded_pow`
kills $(T^n)_{k,a}$. If it has grade above $m-n$, the bound on $T$ kills
$T_{i,k}$. The grade $m-n$ is positive, so `grade_eq` leaves just the
ordinary axis with index $n$ (counting from zero).

`simple_step` identifies the entry from this axis to $i$. For $n+1<m$ the
coroot is the difference for the consecutive indices $n,n+1$. For $n+1=m$
the two choices of $i$ correspond to the difference and the sum with the
last coordinate `none`. In each case `EllipticFiltration.gap` gives height
one from the grade difference, so the new factor is $u$.

## Reflection and the two contributions

`reflect_power` proves

$$
 (T^n)_{i,j}=(-1)^n (T^n)_{j^*,i^*}.
$$

The identity matrix satisfies the formula because pairing is an involution.
In the induction step, expand $T T^n$ on the left and $T^n T$ on the right.
Reindex the sum by $k\mapsto k^*$ and apply `EllipticKilling.skew_entry` to
$T$ and the induction hypothesis to $T^n$.

Finally expand $T^{2m}=T^m T^m$ at $(a^*,a)$. The power bound forces
$d(k)\ge 0$ in the right factor and $d(k)\le 0$ in the left. By
`EllipticFiltration.middle_pair`, only `inl none` and `inr none` remain.
Each contributes

$$
 (T^m)_{a^*,k}(T^m)_{k,a}
 =(-1)^m (T^m)_{k^*,a}(T^m)_{k,a}
 =(-1)^m u^{2m},
$$

since $k^*$ also has grade zero. Adding gives $2(-1)^m u^{2m}$, including
$m=1$ when the first step already reaches the middle plane.
