# The split argument for a complete linear flag

For a complete linear flag over a field `K` as in `RCLike`, let
$d=\dim_{\mathbb R}K$. Assume the defining matrix inclusion, the star
involution and Levi transport by the signed permutation representatives.
`FlagPair.entry_axis` proves that if $H$ satisfies `RayAxis` at the entry
$(i,j)$ with $i\ne j$, then

$$d H = E_{ii}-E_{jj}.$$

In fact the transposition of $i,j$ negates the oriented linear form under
pullback. Equivariance and uniqueness of the trace dual show that the
transposition sends $H$ to $-H$. Thus all diagonal entries away from
$i,j$ vanish and those two are opposite. The split matrix is diagonal
and has real entries. The normalization `RayAxis.value` and `entry_raySum`
give $d(H_{ii}-H_{jj})=2$, fixing the scale and sign.

`entryParameter u` evaluates on $X$ as
$\sum_k u_k d\operatorname{Re} X_{kk}$. This is the convention in which a
positive real diagonal entry $e^x$ has normalized field absolute value
$e^{dx}$. In particular `entryParameter_axis` proves that the argument of
the detected factor is $u_i-u_j$, with the same formula for the real and
complex fields. This concerns an arbitrary parameter of the displayed form.
It does not identify the inducing representation.

The calculation derives the split argument in `LinearDirections.pairFactor`
for the normalization in AGIKMS v3, §1.7 pp. 24–25 and Theorem 1.8.1
p. 27, using the rank-one reduction of §§2.1–2.3. The matrix and trace
formulas here are internal consequences of the complete flag model.
