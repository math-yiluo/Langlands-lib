# Real transversality at the lowering element

`Langlands.Endoscopy.Real.realEllipticCone` proves `RealEllipticConeStatement`. Fix $m>0$, a principal triple $(H,E,F)$ with $H$ the grading element and $F$ the normalized lowering element `nilpotent m`, and a real Lie algebra element $T$. The proof constructs real $X,C$ satisfying

$$
T=[X,F]+C,\qquad [E,C]=0.
$$

This is the tangent space assertion for the affine section through $F$. Local openness is a separate question.

## The real grading

Realness means fixedness under entrywise complex conjugation combined with `realIndex` on both matrix indices. Reindexing the sum for matrix multiplication by this permutation shows that brackets of real elements are real. Subtraction, finite sums and division by a nonzero integer also preserve realness. The two elements $E,F$ are real by `Fixed.quasi`.

The permutation preserves grades because the two axes it can exchange both have grade zero. Thus `EllipticTriple.part` of a real matrix is real in each grade $k$. The grades of the axes lie between $-m$ and $m$ by `grade_le` and `grade_swap`. Each entry therefore occurs exactly once in the sum of the parts for $-2m\le k\le 2m$. By `EllipticTriple.weight`, the part of grade $k$ has weight $2k$ under $\operatorname{ad} H$. Conversely, reading any nonzero entry of a weight vector in `EllipticTriple.bracket` shows that its weight is twice the corresponding grade difference. Hence every weight lies between $-4m$ and $4m$, a bound which also holds for $-H$.

## Solving on positive weights

Write $e=\operatorname{ad} E$, $f=\operatorname{ad} F$ and $h=\operatorname{ad} H$. The argument works for either the given triple or the reversed triple $(-H,F,E)$. For a real vector $V$ of integral weight $d>0$ and an integer $a\ge 0$, `solve_shift` finds a real vector $Y$ of weight $d$ satisfying

$$
(ef+a)Y=V.
$$

Lean inducts on a natural number $n$ with $4m<d+n$. When $n=0$, the weight bound forces $V=0$, so take $Y=0$. In the induction step, $eV$ has weight $d+2$. With the smaller induction parameter and the new shift $d+a$, obtain a real vector $U$ of weight $d+2$ satisfying

$$
(ef+d+a)U=eV.
$$

Then $fU$ has weight $d$, and $Y=(V-fU)/(d+a)$ is real of weight $d$. The equation for $U$ gives $eY=U$. Since $ef-fe=h$, this yields

$$
(ef+a)Y=(d+a)Y+fU=V.
$$

Taking $n=4m$ and $a=0$ gives `solve_positive`.

## Assembling the witnesses

For each homogeneous part $V$ of $T$, `decompose_weight` finds real $W$ such that $efW=eV$. If the weight of $V$ is nonnegative, apply `solve_positive` to $eV$, whose weight is strictly positive. If the weight is negative, apply it to $V$ for the reversed triple to get $feY=V$, and set $W=eY$.

In both cases, $C_V=V-fW$ satisfies $eC_V=0$. The sign in the orbit term is fixed by $[-W,F]=fW$, so take $X_V=-W$. Summing these witnesses over the grade interval gives the required $X,C$ by additivity of the bracket and the identity `sum_part`.
