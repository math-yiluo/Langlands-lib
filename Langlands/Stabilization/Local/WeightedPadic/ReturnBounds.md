# Bounds on a simultaneous return eigenspace

`ReturnBoundsStatement` uses two standard families $J_s:H\to K$ and
$O_s:K\to H$ in opposite directions between finite dimensional fixed spaces
for a common Levi. The base field is nonarchimedean local of characteristic
zero. The open subgroup defining both fixed spaces lies in the common chart
compact subgroup. Let $S$ be a common set of regular parameters for these
families.

Suppose a nonzero endomorphism $T$ of $H$ commutes with every $O_s J_t$ for
$s,t\in S$ and satisfies $O_s J_s T=b(s)T$. There are constants
$k\in\mathbb C^\times$ and $C>0$ such that for every $s\in S$,

$$
b(s)=k|b(s)|,\qquad
\max\{1,\|J_s T\|^2,\|T O_s\|^2\}\le C |b(s)|.
$$

This internal estimate is motivated by the separating forms of
`LevelTestsStatement`. The application to chamber regularity takes $T$ to be
a projection from `ReturnSplittingStatement`. The bounds control the two
operator families in terms of the same scalar whose adjacent ratios occur in
`ReturnRatioStatement`.
