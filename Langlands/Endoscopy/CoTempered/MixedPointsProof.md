# Highest left derivatives of doubled translates

`Langlands.Endoscopy.CoTempered.mixedPoints` proves
[`MixedPointsStatement`](MixedPoints.md) for any real shift and any multisegment
on the chosen cuspidal line. The two calculations come from the GL steps in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, proof of
Lemma 7.1.3, pp. 121–122, invoked again in §7.6, p. 136
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The negative twists in those calculations start at $x+c=-\alpha$ for the
new points. The theorem concerns highest left derivatives of GL Langlands
heads. The Jacquet-module comparisons for classical groups and the conclusions
about packet characters require further arguments.

## From unmatched intervals to head classes

Write $U_y(a)$ for `unmatched a y` and $D_y(a)$ for `leftDerivative a y`.
`MixedPoints.highest` shows that any two head classes of $a$ and $D_y(a)$
satisfy `LDrel` at $y$ of order $|U_y(a)|$. This means that a representative
of the first embeds into the induction of that many copies of the cuspidal at
$x+y$ and a left-reduced representative of the second.

The proof uses `derivativeFacts_LDrel` with `leftCuspidalDerivativeLemma` and
`langlandsSubrepresentationRealization`. Together with
`topUnmatchedCompatibility` and `chainUnmatchedCompatibility`, these facts
let `labelClass_of_headClass` identify every head class with a label of the
Mœglin–Waldspurger dual. Let $J$ be the part of $a$ ending at $y$ or $y-1$.
Apply `headData_of_twoEnd` to $a$ with weight bound $1+\mathrm{weight}(J)$. The label
result holds at every weight, so it supplies the induction premise even when
$J=a$. The two-ending comparison computes the order and derivative on $J$
and restores the other intervals.

## Adding later endings

Suppose every interval of $b$ ends strictly above $y$. Filtering $a+b$ for
endings at $y$ or $y-1$ gives the same multiset as filtering $a$.
By `unmatched_filter`, $U_y(a+b)=U_y(a)$. Since $U_y(a)\le a$ as multisets,
subtracting these occurrences from $a+b$ leaves $(a-U_y(a))+b$. Adding back
the shortened occurrences gives
\[
 D_y(a+b)=D_y(a)+b.
\]
`MixedPoints.highest_add_of_lt_ending` substitutes both identities in the
head-class result. For $y<c$, take $b=\mathrm{doubled}(c,r)$. Induction on
$r$ shows all its endings are at least $c$.

## Removing the first pair

Assume $U_y(a)=0$ for every $y<c+l$. If $a$ has any interval, choose one
with least ending $e$. No interval ends at $e-1$, so `unmatched_of_unblocked`
puts the chosen interval in $U_e(a)$. Hence $e\ge c+l$. This proves
`MixedPoints.ending_ge_of_unmatched_eq_zero` with bound $c+l$ and also covers
the empty multisegment, where the bound is vacuous.

For $j<l\le r$, put $y=c+j$ and $k=r-j-1$. Since $r-j=k+1$, the input is
\[
 \{[y,y],[y,y]\}+\bigl(a+\mathrm{doubled}(y+1,k)\bigr).
\]
Every ending in parentheses is strictly above $y$. Apply the addition result
with the pair as the first multisegment. Both points are unmatched and
shortening either gives the empty multiset. Thus the order is two and the
remaining multisegment is exactly the one in parentheses. This includes
$k=0$, and for $l=0$ there is no step to perform.
