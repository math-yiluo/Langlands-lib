# Finiteness of central translates by trace separation

`Langlands.Stabilization.Geometric.adelicCentralFiniteness` proves
[`AdelicCentralFinitenessStatement`](AdelicCentralFiniteness.md). Let $F$ be a
number field and $Z$ a pairwise commuting family of semisimple matrices in
$M_\iota(F)$ for a finite index set $\iota$. Write $B_{\mathbb A}$ for the
entrywise diagonal image of $B$, abbreviated `toAdelic` in the proof.
Given a compact $K\subseteq M_\iota(\mathbb A_F)$, only finitely many $z\in Z$
have a witness $g\in K$ commuting with every $y_{\mathbb A}$ for $y\in Z$
and satisfying $g-z_{\mathbb A}$ nilpotent. The family may be infinite and
the matrices may be singular.

## A finite tuple that separates the family

The algebra $A=F[Z]$ (`Algebra.adjoin F Z`) is a subspace of the finite-dimensional
matrix space. Choose a basis $(B_i)_{i\in\mathrm{Fin}(r)}$ with `Module.finBasis`.
The proof uses the same tuple for every $z\in Z$,
$$
  \varphi(z)=\bigl(\operatorname{tr}(B_i z)\bigr)_i.
$$
If $\varphi(z)=\varphi(y)$, put $D=z-y$. The linear form
$B\mapsto\operatorname{tr}(BD)$ vanishes on the basis, hence on all of $A$.
In particular $D^n\in A$ gives $\operatorname{tr}(D^{n+1})=0$ for every
$n\geq 0$.

In `isNilpotent_of_trace_pow`, choose an embedding $F\hookrightarrow\mathbb C$.
Entrywise application preserves powers and traces. The associated complex
operator therefore has vanishing positive power traces and is nilpotent by
`Langlands.RealReductive.isNilpotent_of_complex_power_traces`. The matrix to
operator equivalence and the entrywise embedding are injective, so
`IsNilpotent.map_iff` gives nilpotence of $D$ over $F$.

The operators of $z$ and $y$ commute and are semisimple by hypothesis.
Over the perfect field $F$, `Module.End.IsSemisimple.sub_of_commute` makes
their difference semisimple. This nilpotent semisimple operator vanishes by
`Module.End.eq_zero_of_isNilpotent_isSemisimple`. Injectivity of `Matrix.toLin'`
gives $z=y$. This is the separation argument in `eq_of_trace_mul_sub`.

## Trace values at a witness

Fix a witness $g$ for $z$ and write $N=g-z_{\mathbb A}$. For every $B\in A$,
$g$ commutes with $B_{\mathbb A}$ by `commute_toAdelic_of_mem_adjoin`.
Indeed the property holds on the generators, the diagonal embedding sends
scalar matrices to scalar matrices, and commutation is preserved under
sums and products. Pairwise commutativity of $Z$ also gives $Bz=zB$.
Thus $B_{\mathbb A}$ commutes with $N$, making $B_{\mathbb A}N$ nilpotent.

By `Matrix.isNilpotent_trace_of_isNilpotent`, its trace is a nilpotent adele.
Every finite and infinite projection of that adele vanishes in the corresponding
completion field, so the adele is zero (`adeles_eq_zero_of_isNilpotent`).
Expanding the trace and using `trace_toAdelic` gives the identity proved in
`trace_mul_eq_of_witness`,
$$
  \operatorname{tr}(B_{\mathbb A}g)
    =\operatorname{tr}((Bz)_{\mathbb A})
    =\operatorname{diag}_F(\operatorname{tr}(Bz)).
$$

## Compactness and discreteness

For each $i$, the map $g\mapsto\operatorname{tr}((B_i)_{\mathbb A}g)$ is
continuous by continuity of matrix multiplication and trace. Its image of
$K$ is compact. The principal adeles form a closed discrete subgroup by
`Langlands.Global.principalAdelesDiscrete`, so their intersection with this
image is compact and discrete, hence finite. The diagonal embedding is
injective, so the preimage in $F$ is finite (`finite_diagonal_preimage`).
The trace identity puts $\varphi(z)_i$ in this finite preimage for every
$z$ with a witness. The image of the set in question lies in a finite
product of finite sets (`Set.Finite.pi`). Injectivity on $Z$ now proves
finiteness by `Set.Finite.of_finite_image`.

## Relation to the trace formula

The matrix criterion is derived for the central translates in James Arthur,
*A stable trace formula III. Proof of the main theorems*, §2, pp. 15–18,
Lemma 2.1, and §9, pp. 129–131, equations (9.3)–(9.4) and the ensuing
coefficient comparisons (`arthur-stable-trace-formula-III`, PDF SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).
The proof uses the algebra $F[Z]$ because it contains every power of every
difference used in the [statement's derivation](AdelicCentralFiniteness.md).
Applying the criterion to a distribution requires a matrix realization and
a compact support bound that supply the witnesses.
