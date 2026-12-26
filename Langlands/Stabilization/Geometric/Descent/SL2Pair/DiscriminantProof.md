# The shifted adjoint polynomial of the quarter turn in SL₂ × SL₂

`Langlands.Stabilization.Geometric.Descent.SL2Pair.discriminant` proves
[`DiscriminantStatement`](Discriminant.md). Let $G=\mathrm{SL}_2\times\mathrm{SL}_2$
over $\mathbb Q$, and let $c$ be the rational point of [Jordan](Jordan.md) whose
coordinates are the quarter turn
$r=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ and $1$. The
[generalized Weyl polynomial](../../Admissibility.md) of $c$ is the
characteristic polynomial of $\operatorname{Ad}(c)-1$ on the Lie algebra, that
is, $\det((1+X)I-\operatorname{Ad}(c))$. The proof shows that it equals
$P=X^4(X+2)^2$ (`rotationPolynomial`). The two remaining clauses then follow
from the arithmetic of $P$ that [Discriminant](Discriminant.md) already
contains. The Lie-algebra computation is done over an arbitrary field $k$,
then specialized to $\mathbb Q$.

## The Lie algebra of a product

For group schemes $G_1$, $G_2$ over a field $k$, `lieProductLinear` pairs the
differentials `Lie.targetMapLinear` of the two projections of $G_1\otimes G_2$.
A tangent vector is a dual-number point of the product reducing to $1$, and
`productPointsEquiv` identifies points of the product with pairs of points.
This gives injectivity. For surjectivity, a pair of tangent vectors lifts to a
dual-number point of the product. By `productPointsEquiv_naturality` its
reduction corresponds to the pair of reductions, which is $(1,1)$. The
resulting linear equivalence is `lieProductEquiv`:
$$
\operatorname{Lie}(G_1\times G_2)\cong\operatorname{Lie}G_1\times\operatorname{Lie}G_2 .
$$

The differential of a homomorphism intertwines the adjoint actions
(`lieKernelHomLinear_adjoint`). Applied to the two projections, this shows in
`lieProductEquiv_adjoint` that $\operatorname{Ad}(g)$ acts factorwise through
the projections $g_1$, $g_2$ of $g$. The characteristic polynomial is invariant
under conjugation by a linear equivalence (`LinearEquiv.charpoly_conj`) and is
multiplicative on product maps (`LinearMap.charpoly_prodMap`). Together they give
`charpoly_adjoint_sub_one_product`:
$$
\chi_{\operatorname{Ad}(g)-1}=\chi_{\operatorname{Ad}(g_1)-1}\,\chi_{\operatorname{Ad}(g_2)-1}.
$$

## Trace-zero coordinates on the Lie algebra of SL₂

The dual-number matrix coordinates `SpecialLinear.FinSucc.lieMatrix` are
injective, take trace-zero values, and reach every trace-zero matrix
(`lieMatrix_injective`, `trace_lieMatrix`, `exists_lieMatrix_eq`). A trace-zero
matrix $\left(\begin{smallmatrix}a&b\\d&-a\end{smallmatrix}\right)$ is determined by
$(a,b,d)$, since its lower right entry is $-a$ (`lower_right_of_trace`).
Therefore `lieCoordinates` is a linear equivalence of $\operatorname{Lie}\mathrm{SL}_2$
with $k^3$, and `finrank_lie` gives dimension three.

By `SpecialLinear.FinSucc.lieMatrix_adjoint`, the adjoint action of a constant
point becomes conjugation $Y\mapsto gYg^{-1}$ by its matrix. For the constant
point attached to $r$, `affine_toUnit` identifies pullback along the identity of
the base with `GaloisPointComparison.rationalCoeffEquiv`. Then
`Endoscopy.EllipticSL2.rationalMatrix_eq_root` shows in `affinePointsEquiv_rotation`
that its matrix is $r$. Multiplying out,
$$
r\begin{pmatrix}a&b\\d&-a\end{pmatrix}r^{-1}=\begin{pmatrix}-a&-d\\-b&a\end{pmatrix},
$$
so in the coordinates $(a,b,d)$ (`traceZeroEntries_rotation`) the adjoint action
of $r$ has matrix
$$
M=\begin{pmatrix}-1&0&0\\0&0&-1\\0&-1&0\end{pmatrix}
$$
(`rotationMatrix`). `lieCoordinates_conj_rotation` transports
$\operatorname{Ad}(r)-1$ to $M-I$. Expanding the three-by-three determinant in
`charpoly_rotationMatrix` gives $\chi_{M-I}=X(X+2)^2$, and hence
`charpoly_rotation`. For the identity, $\operatorname{Ad}(1)-1=0$ on a
three-dimensional space, so `charpoly_one` gives $X^3$.

## The quarter turn and the statement

`c_fst` and `c_snd` read off the two projections of $c$ from its definition
through `coordinates`: they are the rational points with matrices $r$ and $1$.
Thus `weylPolynomial_c`, valid over every field $k$ and for every connected
reductivity witness, gives
$$
\det((1+X)I-\operatorname{Ad}(c))=X(X+2)^2\cdot X^3=X^4(X+2)^2 .
$$

Over $\mathbb Q$, `discriminant` rewrites with this identity. The generalized
Weyl discriminant `weylDiscriminant` is the trailing coefficient, which
`rotationPolynomial_trailing` computes as $4$. The two admissibility
equivalences are `rotationPolynomial_admissible_iff` and
`rotationPolynomial_adelicAdmissible_iff` for $F=\mathbb Q$. The definitions of the
generalized Weyl discriminant and of admissibility follow J. Arthur,
*A stable trace formula I. General expansions*, §1, pp. 15–17, as recorded in
[Admissibility](../../Admissibility.md).
