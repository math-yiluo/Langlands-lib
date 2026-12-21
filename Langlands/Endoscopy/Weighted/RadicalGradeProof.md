# Integrating an inflated test over the radical

`Langlands.Endoscopy.Weighted.radicalGrade` proves both parts of
[`RadicalGradeStatement`](RadicalGrade.md). The proof derives the finite
average and the volume factor from a single count of fibres. It uses the
split lattice and reduction hypotheses in the statement, leaving their
verification in particular Lie algebras separate.

## Counting fibres in the ambient group

For a surjective homomorphism $r:S\to B$ from an additive subgroup of $U$
to a finite additive group, write $C_b=\{n\in S\mid r(n)=b\}$ as a subset
of $U$. Choose $x\in S$ with $r(x)=b$. Then `gradeFibre_translate` gives

$$
C_b=\{n\in U\mid -x+n\in C_0\}.
$$

Suppose $C_0$ is compact and open. Each preimage is open by continuity of
translation and has the same finite Haar measure as $C_0$ by
`measure_preimage_add`. The fibres are pairwise disjoint and cover $S$.
Thus `gradeFibre_mass` applies `measureReal_iUnion_fintype` to obtain

$$
\operatorname{vol}(S)=\sum_{b\in B}\operatorname{vol}(C_b)
=|B|\operatorname{vol}(C_0).
$$

## The integral at a Levi element

If $y\notin P$, split lattice membership forces $e(y)+f(n)\notin T$ for
every $n$, so the integrand and the inflated Levi average both vanish.
For $y\in P$, set $g(b)=\psi(i(q(y))+j(b))$. The same membership test and
the compatibility of the reductions give the pointwise identity

$$
R\psi(e(y)+f(n))=\sum_{b\in B}\mathbf 1_{C_b}(n)\,g(b).
$$

Indeed, outside $S$ both sides vanish, and inside $S$ only the term
$b=r(n)$ contributes. Each constant restricted to its compact open fibre
and extended by zero is integrable. Integrating the finite sum with
`integral_finsetSum` and `integral_indicator_const` gives

$$
\operatorname{vol}(C_0)\sum_b g(b)
=\operatorname{vol}(S)\left(|B|^{-1}\sum_b g(b)\right).
$$

The cancellation in $\mathbb C$ is valid since $B$ contains zero.

## The two volume ratios

Put $v_i=\operatorname{vol}(S_i)$. The inclusion $S_{i+1}\subseteq S_i$
and the kernel hypothesis identify the zero fibre of $r_i$ in $U$ with
$S_{i+1}$. Applying the count at every step gives $v_i=|B_i|v_{i+1}$.
The lemma `volume_product` separates the last factor by
`Fin.prod_univ_castSucc` and proves by induction that

$$
v_0=\left(\prod_{i=0}^{k-1}|B_i|\right)v_k.
$$

The terminal subgroup is compact and open and contains zero, so its Haar
measure is finite and positive. Division by $v_k$ gives the forward ratio,
and `inv_div` gives the reverse ratio. The base case $k=0$ gives the empty
product and both ratios equal one.
