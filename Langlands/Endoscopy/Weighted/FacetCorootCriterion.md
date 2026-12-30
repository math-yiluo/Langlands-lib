# Testing preservation of split bounds on coroots

`Facet.Chart.CorootTest.criterion` gives an internal criterion for an
endomorphism $T$ of the geometric Lie algebra to preserve and reflect every
split bound $B_d$ at $v$. Assume that $T$ preserves brackets, $T-1$ is
nilpotent, and the $a$-component of $TX_a$ equals $X_a$. Also assume
that $\delta H=TH-H$ has strictly positive cocharacter weights for every
toral tangent $H$. Write $w(a)$ for the cocharacter weight of a root.

The test is
\[
 \pi_a\delta H_a\in B_0\qquad(a\in R),
\]
where $H_a$ is the coroot tangent. Necessity follows from integrality of
$H_a$ and stability of split bounds under subtraction and projection.
For sufficiency, `weight_induction` uses the strict order induced by $w$
on the finite set of component labels, including the toral label.

## Toral columns

For $H\in B_d$ toral, `bound_diff` proves $\delta H\in B_d$ one component
at a time. The toral component vanishes by positivity. Projecting
$[TH_a,TH]=0$ to the root $a$ gives the equation from `commutation_eq`
\[
 2\pi_a\delta H = a(H)\pi_a\delta H_a - \pi_a[\delta H_a,\delta H].
\]
The first term has depth at least $d$ by the test. Each contributing pair
in the bracket has positive weights adding to $w(a)$, hence both weights
are strictly smaller. The induction hypothesis applies at depths zero and
$d$ respectively. `bound_lie_component` gives the bound for the bracket,
and two is a unit whenever a root occurs.

## Root columns and reflection of the bound

`bound_root` proves $TX_a\in B_{v(a)}$. The diagonal projection is given.
For any other component $m$, `separate` supplies an integral coroot $H$
with $\lambda_m(H)-a(H)$ a unit. The relation $T[H,X_a]=[TH,TX_a]$
gives `root_eq`
\[
 (\lambda_m(H)-a(H))\pi_m TX_a=-\pi_m[\delta H,TX_a].
\]
Here $\delta H$ has depth at least zero by the toral result. Its positive
support ensures that the components of $TX_a$ contributing on the right
have smaller weight than $m$. This proves the required bound by induction.
Adding and scaling the columns gives $T B_d\subseteq B_d$ for all $d$.

Finally, `bound_of_nilpotent` starts from $TY\in B_d$ and $(T-1)^jY=0$.
For $j>0$, $T(T-1)Y=T(TY)-TY$ belongs to $B_d$, so induction on $j$
gives $(T-1)Y\in B_d$. Subtracting this vector from $TY$ gives $Y\in B_d$.
