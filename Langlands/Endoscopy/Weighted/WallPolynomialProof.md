# Polynomial expressions with a common wall denominator: proof

`Langlands.Endoscopy.Weighted.Unramified.TorusCancellation.wallPolynomial`
proves [`WallPolynomialStatement`](WallPolynomial.md). The statement page
explains where the algebra `wallAlgebra F ι β` comes from (Arthur, *The
local behaviour of weighted orbital integrals*, §3, and Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5). The proof
uses only `Algebra.adjoin_induction`, `Submodule.span_mul_span` and the
character identity `torusEval_add` with `spaceMonomial` from
[TorusCancellationProof](TorusCancellationProof.md).

Write $W(b)=\prod_j(b^{\beta_j}-1)$ for `walls β b` and $y(b)=W(b)^{-1}$,
with $0^{-1}=0$.

## Spans of fixed integration degree

`wallSpan F ι β D` is the $F$-span of the functions
$$
(b,z)\longmapsto b^{\alpha}\,q(z)\,y(b)^m,
$$
where $\alpha$ is an integral character, $q$ is a polynomial in the
integration variables of total degree at most $D$, and $m\ge0$.

* `wallSpan_mono`: the spans increase with $D$.
* `one_mem_wallSpan`: the constant one is the generator with $\alpha=0$,
  $q=1$ and $m=0$, so it lies in degree $0$.
* `mul_mem_wallSpan`: if $f$ has degree $D$ and $g$ has degree $E$, then
  $fg$ has degree $D+E$. By `Submodule.span_mul_span` it suffices to
  multiply two generators. Then
  $b^{\alpha}q\,y^m\cdot b^{\alpha'}q'\,y^{m'}=b^{\alpha+\alpha'}(qq')\,y^{m+m'}$
  by `torusEval_add`, and `MvPolynomial.totalDegree_mul` bounds the degree
  of $qq'$ by the sum of the degrees.

`exists_mem_wallSpan` shows that every element of `wallAlgebra F ι β` lies
in some `wallSpan F ι β D`, by `Algebra.adjoin_induction`. A character
$b^\alpha$ and the function $y$ are generators of degree $0$, and a
coordinate $z_i$ is the generator with $\alpha=0$, $q=X_i$, $m=0$ of
degree $1$. A scalar $r$ is $r\cdot1$ in degree $0$. A sum uses the
maximum of the two degrees and a product uses their sum.

## Continuity in the integration variables

`continuous_of_mem_wallAlgebra` fixes a torus parameter $b$ and shows that
$z\mapsto f(b,z)$ is continuous for every $f$ in `wallAlgebra F ι β`, again
by `Algebra.adjoin_induction`. Characters, $y$ and scalars are constant in
$z$, a coordinate is a projection, and sums and products of continuous
functions are continuous because $F$ is a topological ring. Nothing is
assumed about $W(b)$, so this holds also when $b$ lies on a wall.

## One triangular stage

Take a single auxiliary coordinate $y$ of degree $\delta=0$, that is
`n = 1`, `δ = fun _ => 0` and `y = fun _ b _ => (walls β b)⁻¹` in
`TriangularOutput`.

* `triangular_wallsInv`: the stage equation is $W\cdot y=1$ with the list
  $\beta$ itself, whose entries are nonzero by hypothesis and whose product
  $W$ is nonzero on $T$. The right side $1$ is `spaceMonomial 0 1`, in
  degree $0$, times the empty product of earlier coordinates. The equation
  $W(b)y(b)=1$ holds for every $b\in T$, hence near one within $T$.
* `generated_of_mem_wallSpan`: a generator $b^\alpha q\,y^m$ of
  `wallSpan F ι β D` is `spaceMonomial α q`, which lies in
  `space F I ι D`, times the product of $m$ copies of the coordinate
  $y$, whose degrees sum to $0$. Hence every element of
  `wallSpan F ι β D` is itself in the span required by `generated` with
  bound $D$, and equals that expression for all $b$ and $z$.

## The statement

Given the finite family $f_{\omega,k}$, `exists_mem_wallSpan` chooses a
degree $D_{\omega,k}$ for each entry. Since $\Lambda\times\kappa$ is
finite, $D=\sup_{\omega,k}D_{\omega,k}$ is a natural number and
`wallSpan_mono` places every entry in `wallSpan F ι β D`. For each
$\omega$ the single stage above then makes $f_\omega$ a
`TriangularOutput T D`, and `continuous_of_mem_wallAlgebra` gives the
continuity of each $f_{\omega,k}(b,\cdot)$. The hypothesis that $W$ is
nowhere zero on $T$ is used only in the stage equation.
