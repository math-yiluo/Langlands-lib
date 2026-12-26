# The shape $\varphi_0 \boxtimes S_2$ of a mixed tensor block: proof

`mixedBlockShape` proves `MixedBlockShapeStatement` (AGIKMS Proposition 4.5.2, §7.6).
Let $\tau$ be an L-representation of $W_E \times \mathrm{SL}_2(\mathbb C)$ of degree $h$. Assume
$\tau$ is trivial on the Deligne $\mathrm{SL}_2$ and its Weil–Deligne restriction has the single
Jordan–Hölder constituent $b$. Let $A$ be an A-representation simultaneously conjugate to
`arthurBlock τ a 2`, that is, to $\tau \boxtimes S_a \boxtimes S_2$. Under these assumptions
the proof builds a `MixedOperators.Shape A` with base
$\varphi_0 = \tau \boxtimes S_a$, of degree $h a$. The proof is unconditional: it takes no
other Library statement as a hypothesis.

## Irreducibility of $\tau$ on the Weil group

Because $\tau$ is trivial on the Deligne $\mathrm{SL}_2$, `wdWeil_eq_of_trivial` shows
that `wdWeil (artinNorm F E) τ` is the restriction of $\tau$ to $W_E$. The constituents
`weilConstituents` come from the chosen composition series, and `card_weilConstituents`
shows that their number is the length of that series. The proof reads the coefficients of
`seriesSum` off generator by generator. So a single constituent means a series of length
one, and `isIrreducible_of_matrixConstituents` concludes $\bot \lessdot \top$ in the lattice
of subrepresentations. In other words, $\tau|_{W_E}$ is irreducible, and in particular
$h > 0$.

## Temperedness of $\tau$

Write the conjugacy as $P\,A(t)\,P^{-1} = \mathrm{reindex}_e\,(\tau\boxtimes S_a\boxtimes S_2)(t)$.
At $t = ((w,1),1)$ the two symmetric powers act by the identity. Hence
$\tau(w,1)$ is the submatrix of $P\,A((w,1),1)\,P^{-1}$ at the indices $e(i,0,0)$. This is a
fixed continuous function of $A((w,1),1)$. `boundedOnWeil_of_continuous` states that a
continuous image of a relatively compact set of matrices is relatively compact, and so
`tempered_of_simConj` deduces `TemperedL τ` from the boundedness of $A$ on $W_E$.

## The base $\varphi_0$

`baseRep τ ht a` starts from the block `GlobalGL.blockRep a τ` and exchanges the two
$\mathrm{SL}_2$ factors with `swapRep`. Its value at $((w,d),c)$ is the Kronecker product
$\tau(w,c) \otimes S_a(d)$ (`baseRep_apply`). Its boundedness on $W_E$
(`blockRep_bounded`) comes from `boundedOnWeil_tensor`, since $S_a(1) = 1$ is
constant. It is trivial on the Arthur factor because $\tau$ is trivial on $\mathrm{SL}_2$.
This gives the field `tempered` of the shape.

## Irreducibility of $\varphi_0$

`baseRep_irreducible` reduces irreducibility to spanning. If the matrices of a family span all
matrices, a subspace stable under the family is $0$ or everything (`eq_bot_or_top_of_span`):
from a nonzero $x$ with $x_i \ne 0$ the rank-one matrix $y\,e_i^{\mathsf T}/x_i$ sends $x$
to any prescribed $y$. The Kronecker products $\tau(w,1)\otimes S_a(d)$ span all
$ha \times ha$ matrices by `ShapeParity.span_tensorMatrix`. Its two inputs are:

* the matrices $\tau(w,1)$ span all $h \times h$ matrices (`span_of_isIrreducible`, by
  Burnside's theorem `LinearAlgebra.matrix_span_eq_top_of_irreducible`);
* the matrices $S_a(d) = $ `GlobalGL.arthurHom a d` span all $a \times a$ matrices
  (`arthur_span`), since $S_a$ is irreducible.

This file proves the irreducibility of $S_n$ directly (`arthur_irreducible`):

* The torus element `GlobalGL.arthurTorus` acts diagonally with the pairwise distinct
  eigenvalues $2^{\,n-1-s}/2^{s}$ (`torus_eq`, `weight_injective`).
* Applying the operators $S_n(\text{torus}) - \lambda$ for the eigenvalues $\lambda \ne$
  `weight n k` projects onto the $k$-th coordinate line. Hence a stable subspace containing a
  vector with nonzero $k$-th coordinate contains $e_k$ (`single_mem`).
* The upper unipotent $\begin{psmallmatrix}1&1\\0&1\end{psmallmatrix}$ sends $e_k$ to a
  vector with $0$-th coordinate $1$, so the subspace contains $e_0$.
* The lower unipotent $\begin{psmallmatrix}1&0\\1&1\end{psmallmatrix}$ sends $e_0$ to the
  vector of coefficients of $(1+X)^{n-1}$. Its coordinates $\binom{n-1}{i}$ are all
  nonzero, so the subspace contains every $e_i$.

## Trace

The trace of $A$ at $((w,d),c)$ equals the trace of `arthurBlock τ a 2` there
(`SimConj.trace_eq`). `trace_arthurBlock` writes the latter as
$\operatorname{tr}\tau(w,1)\cdot\operatorname{tr}S_a(d)\cdot\operatorname{tr}S_2(c)$.
`ShapeParity.trace_tensorMatrix` gives the trace of $\varphi_0((w,d),c)$ as
$\operatorname{tr}\tau(w,c)\cdot\operatorname{tr}S_a(d)$, and $\tau(w,c) = \tau(w,1)$ by
triviality on $\mathrm{SL}_2$. The standard representation `Index.planeRep _ true` takes the
value $c$ (`planeRep_true_val`), and $\operatorname{tr}S_2(c) = \operatorname{tr}c$
(`trace_arthurHom_two`). Together these give the field `trace` of the shape.
