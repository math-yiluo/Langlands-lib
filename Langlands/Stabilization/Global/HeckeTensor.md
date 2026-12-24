# Fixed vectors and products of characters

Arthur, *The Endoscopic Classification of Representations*, §3.5,
pp. 161–162, uses products of local characters in the proof of
Proposition 3.5.1, around (3.5.9)–(3.5.11). `HeckeTensorStatement` states
an analytic step for this application. It works with the integrated
representations `TestAction` and assumes the basis formula and linearity
for the trace of trace-class operators.

Let $R$ act on the global Hilbert space, and let $U$ be a set of
translations in the group $H$. `Invariant` means $f(gx)=f(x)$ for $g\in U$.
The first assertion puts the image of $R(f)$ in `Fixed`, the vectors
fixed by every $R(g)$ for $g\in U$. This follows by translating the Haar
integral on the left. If the only such vector is zero, both the operator
and its trace vanish.

For a finite set $S$ of places, let $P_v$ act on local Hilbert spaces.
`ProductBasis` specifies a Hilbert basis of the global space in two
parts. The first consists of fixed vectors indexed by tuples of local
basis indices. The second is orthogonal to every fixed vector. Write
$e_i$ for a vector of the first part and $e_{v,i_v}$ for its local
coordinates. On the support of the outside test $u$, the assumed
matrix coefficient identity is

$$
 u(x)\langle e_i,R(x)e_j\rangle
  =\prod_{v\in S}
    \langle e_{v,i_v},P_v(p_v(x))e_{v,j_v}\rangle .
$$

This convention allows $u$ to cancel a central character. The support
is measurable, and $p$ pushes the restriction of global Haar measure to
that support forward to $c>0$ times the product of the local Haar
measures, which are assumed individually sigma-finite.

For $f(x)=b\bigl(\prod_v g_v(p_v(x))\bigr)u(x)$, integrating the diagonal
of the displayed identity gives $bc$ times the product of the local
diagonals of $P_v(g_v)$. The remaining diagonal entries are zero by
the fixed-vector assertion. The trace formula in the statement is

$$
 \operatorname{tr}R(f)=bc\prod_{v\in S}\operatorname{tr}P_v(g_v).
$$

The basis formula permits summation by finite boxes since the trace
diagonals are absolutely summable. The Hilbert bases, matrix
coefficients and measure comparison are hypotheses of this reduction.
The statement does not construct the restricted tensor representation.
