# The upper rectangle on the line of standard exponents: proof

`Langlands.Endoscopy.CoTempered.MainDiagram.upperRectangle` proves
[`MainDiagram.UpperRectangleStatement`](UpperRectangle.md), which isolates
Steps 1 and 2 of AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, Theorem 6.5.1
(pp. 114–115; source `agikms-2410-13504-v3-pdf`). The theorem uses only
the hypotheses of the statement and the axioms `propext`,
`Classical.choice` and `Quot.sound`.

The argument has the shape of the statement. The two composites agree at
purely imaginary exponents by multiplicativity. Their coefficients are
then continued along the auxiliary line to the point $1$, which is the
standard parameter.

## Purely imaginary exponents

`Rectangle.leftPath_eq_rightPath` shows that `A.leftPath = A.rightPath`
for a rectangle `A` with `A.TemperedValues w₁ w₂ u`, provided $u$
commutes with $w_1$. Let `T` be the multiplicative system supplied by
`TemperedValues`. Two applications of `Multiplicative.comp` put

$$
\mathrm{bottom}\circ\mathrm{long}\circ\mathrm{reorder}
\quad\text{at}\quad u(w_1w_2)
$$

and

$$
\mathrm{long}'\circ\mathrm{reorder}'\circ\mathrm{sorted}
\quad\text{at}\quad w_1\bigl(w_2(w_2^{-1}uw_2)\bigr)
$$

in the graph of `T`. In each product the label of the later arrow stands
on the left, as `Multiplicative.comp` prescribes. Group
cancellation and $w_1u=uw_1$ give

$$
w_1\bigl(w_2(w_2^{-1}uw_2)\bigr)=w_1uw_2=uw_1w_2.
$$

So both composites from $P_2$ to $P'_0$ lie in the graph at the same
label, and `Multiplicative.unique` identifies them.

## An identity theorem on the auxiliary line

`eq_one_of_eq_on_imaginary` is the analytic step. Let $a,b:\mathbb C\to
\mathbb C$ be meromorphic on $\mathbb C$ and continuous at $1$, and
suppose $a(z)=b(z)$ whenever $\operatorname{Re}z=0$. Then $a(1)=b(1)$.

The proof applies `MeromorphicAt.eventually_eq_zero_or_eventually_ne_zero`
to $d=a-b$ at $0$. Suppose $d$ is nonzero on a punctured neighbourhood
of $0$. The map $t\mapsto ti$ sends the punctured neighbourhoods of $0$
in $\mathbb R$ to punctured neighbourhoods of $0$ in $\mathbb C$, so
$d(ti)\ne0$ for some real $t$. This contradicts $d(ti)=0$. Hence $d$
vanishes on a punctured neighbourhood of $0$, and
`meromorphicOrderAt_eq_top_iff` gives meromorphic order $\top$ at $0$.
The plane is connected, so `MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected`
gives order $\top$ at $1$. Thus $a=b$ on a punctured neighbourhood of
$1$. By continuity at $1$, both $a(1)$ and $b(1)$ are limits of $a$
along the punctured neighbourhoods of $1$. Limits are unique, so
$a(1)=b(1)$.

## Continuation to the parameter one

`Rectangle.path_eq_of_continues` takes a family `Y : ℂ → Rectangle`
satisfying `Rectangle.Continues Y`, with `(Y z).leftPath =
(Y z).rightPath` for every $z$ with $\operatorname{Re}z=0$. It concludes
that the two paths of `Y 1`, or of any rectangle equal to it, agree
pointwise.

Let `input` and `output` be the charts in `Continues`. Since `input 1`
is surjective, each section of $(Y\,1).P_2$ is `input 1 f` for some `f`.
Since `output 1` is injective, it suffices to compare the images of the
two paths under `output 1`. A vector of a vector space over $\mathbb C$
is zero if every linear functional vanishes on it
(`Module.forall_dual_apply_eq_zero_iff`). So it suffices to show, for
every `l`, that $a(1)=b(1)$ for

$$
a(z)=l\bigl(\mathrm{output}_z((Y z).\mathrm{leftPath}(\mathrm{input}_z f))\bigr),\qquad
b(z)=l\bigl(\mathrm{output}_z((Y z).\mathrm{rightPath}(\mathrm{input}_z f))\bigr).
$$

These are the two coefficients controlled by `Continues`. They are
meromorphic on $\mathbb C$ and continuous at $1$, and they agree on the
imaginary axis by hypothesis. The previous section gives $a(1)=b(1)$.

## The auxiliary line and assembly

`through_one` shows `through p 1 = p`: each coordinate is
$i\operatorname{Im}p_j+\operatorname{Re}p_j=p_j$. `through_re` shows
that every coordinate of `through p z` has real part zero when
$\operatorname{Re}z=0$. Indeed, the real part of
$i\operatorname{Im}p_j+z\operatorname{Re}p_j$ is
$\operatorname{Re}z\cdot\operatorname{Re}p_j$.

`upperRectangle` intersects the two eventual hypotheses on
$\mathcal N_{\ne}(0)$. Fix such an $s$, write $p$ for
`exponents b e s` and $Y(z)$ for `X (through p z)`. For
$\operatorname{Re}z=0$ the parameter `through p z` has purely imaginary
coordinates, so `TemperedValues` holds at $Y(z)$, and the first section
gives `(Y z).leftPath = (Y z).rightPath`. The continuation hypothesis at
$s$ is `Rectangle.Continues Y`. By `through_one` and the specialization
hypothesis, $Y(1)=X(p)$ is `(F s).rectangle (B s)`. The previous section
then gives, for every section `f` of $(F\,s).P_2$,

$$
B_s\bigl(\mathrm{long}(\mathrm{reorder}\,f)\bigr)
=\mathrm{long}'\bigl(\mathrm{reorder}'(\mathrm{sorted}\,f)\bigr)
$$

where the unprimed arrows are those of the column `(F s).left`, the
primed arrows those of `(F s).right`, and `sorted` is `(F s).sorted`.
This is `(F s).Upper (B s)` by the definitions of `Fiber.rectangle` and
of the two paths.
