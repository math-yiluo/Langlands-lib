# Removing torus denominators from norms in a polynomial chart: proofs

`Langlands.Endoscopy.Weighted.Unramified.TorusCancellation.torusCancellation`
proves [`TorusCancellationStatement`](TorusCancellation.md), the conjunction of
`RepresentationStatement`, `DivisionStatement` and `NormStatement`. The three
clauses are proved as `laurentRepresentation`, `wallDivision` and
`polynomialNorm`. The proof follows the outline on the page of the statement,
which places the step in Arthur, *The local behaviour of weighted orbital
integrals*, §3, and Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.5. It uses only induction over the spanning set of the
space, polynomial identity on boxes with infinite sides
(`MvPolynomial.funext_set`), density and continuity. No hypothesis on the
characteristic of $F$ is needed.

Throughout, $b$ is a point of the split torus `Torus F I`, $b^\beta$ is
`eval β b`, $x$ is a point of $F^\iota$, and $t=b^\alpha$.

## Characters and the retraction

`torusEval_add`, `torusEval_zsmul` and `torusEval_one` record
$b^{\alpha+\beta}=b^\alpha b^\beta$, $b^{n\alpha}=(b^\alpha)^n$ and
$1^\alpha=1$. `torusEval_split` writes $b^\beta$ in $F$ as
$\prod_i b_i^{\beta_i^+}(b_i^{-1})^{\beta_i^-}$ with
$\beta_i^+=\max(\beta_i,0)$ and $\beta_i^-=\max(-\beta_i,0)$.

For integral $\alpha,\nu$, `wallRetract α ν` is the map
$r(b)_i=b_i\,(b^\alpha)^{-\nu_i}$, that is $r(b)=b\,\nu(b^\alpha)^{-1}$.
`torusEval_wallRetract` computes
$$r(b)^\beta=b^\beta\,(b^\alpha)^{-\langle\beta,\nu\rangle},
\qquad \langle\beta,\nu\rangle=\textstyle\sum_i\beta_i\nu_i .$$
If $\langle\alpha,\nu\rangle=1$, as for a `Primitive` character, then
$r(b)^\alpha=1$ for every $b$ (`torusEval_wallRetract_self`). Further
$r(1)=1$ (`wallRetract_one`) and $r$ is continuous
(`continuous_wallRetract`).

## Induction over the space

`spaceMonomial β p` is the generator $b^\beta p(x)$ of `space F I ι D`, and
`space_induction` is induction over the span. The following hold for every
$f$ in the space.

- `space_comp_mem`: if a map $\rho$ of the torus pulls each character back to a
  character, then $(b,x)\mapsto f(\rho(b),x)$ lies in the same space. This
  applies to $r$, since $r(b)^\beta=b^{\beta-\langle\beta,\nu\rangle\alpha}$.
- `space_exists_polynomial`: for fixed $b$, $x\mapsto f(b,x)$ is the
  evaluation of a polynomial.
- `space_exists_laurent`: for fixed $x$ there are $N\in\mathbb N^I$ and a
  polynomial $Q$ in variables indexed by $I$ with
  $\bigl(\prod_i b_i^{N_i}\bigr)f(b,x)=Q(b)$ for all $b$. For a generator take
  $N_i=\beta_i^-$; for sums multiply each representative by the other
  monomial factor.
- `space_continuous`: for fixed $x$, $b\mapsto f(b,x)$ is continuous on the
  torus (over a nontrivially normed field), since characters are continuous
  (`continuous_torusEval`).
- `space_sub_wallRetract`: there is $g$ in the same space with
  $$f(b,x)-f(r(b),x)=(b^\alpha-1)\,g(b,x)\quad\text{for all }b,x.$$
  For a generator with $m=\langle\beta,\nu\rangle$ the left side is
  $b^\beta(1-t^{-m})p(x)$. The private lemma `one_sub_zpow_eq` gives
  $n,e,c$, independent of $y$, with
  $1-y^{-m}=(y-1)\,c\sum_{j<n}y^{e+j}$ for all $y\ne0$. It comes from the
  telescoping identity $y^{e+n}-y^e=(y-1)\sum_{j<n}y^{e+j}$, with
  $(n,e,c)=(m,-m,1)$ for $m\ge0$ and $(|m|,0,-1)$ for $m<0$. Hence
  $g=\sum_{j<n}c\,b^{\beta+(e+j)\alpha}p(x)$. Every term keeps the factor
  $p(x)$, so the degree bound in $x$ is preserved. The general case follows
  by linearity.

## Representation

`represents_spaceMonomial` represents $b^\beta q(x)$ by
$$p=\prod_i X_{(\mathrm{inl},\mathrm{inl})\,i}^{\beta_i^+}\,
X_{(\mathrm{inl},\mathrm{inr})\,i}^{\beta_i^-}\cdot \operatorname{rename}_{\mathrm{inr}}(q).$$
Substituting arbitrary constants $z$ for the torus and inverse variables
turns $p$ into $C(c)\,q$ for a constant $c$. Its total degree is at most that
of $q$ by `MvPolynomial.totalDegree_smul_le`, hence at most $D$. Evaluating $p$
at `splitParameters b` and $x$ gives $b^\beta q(x)$ by `torusEval_split`.
`laurentRepresentation` extends this to the span: representatives add and
scale, and the degree bound survives by `MvPolynomial.totalDegree_add` and
`MvPolynomial.totalDegree_smul_le`.

## Division

`wallDivision` takes a primitive $\alpha$ with $\langle\alpha,\nu\rangle=1$, a
nonempty open $U$, and $f$ in the space such that for each $x\in U$,
$f(b,x)=0$ for $b$ near one with $b^\alpha=1$. With $g$ from
`space_sub_wallRetract` it suffices to show $f(r(b),x)=0$ for all $b$ and $x$.

1. Fix $x\in U$. Since $r$ is continuous with $r(1)=1$ and $r(b)^\alpha=1$,
   $f(r(b),x)=0$ for $b$ near one. Apply `space_exists_laurent` to
   $f\circ r$: $\bigl(\prod_i b_i^{N_i}\bigr)f(r(b),x)=Q(b)$.
   `exists_box_of_mem_nhds_one` shows that a neighborhood of one in the torus
   contains all unit points of a box $\prod_i s_i$ with each $s_i\subseteq F$
   infinite. Indeed `Units.val` is an open embedding (`IsOpenUnits`) and
   neighborhoods in a nontrivially normed field are infinite. So $Q$ vanishes
   on such a box and $Q=0$ by `MvPolynomial.funext_set`. The monomial factor
   never vanishes, so $f(r(b),x)=0$ for all $b$.
2. Fix $b$. By `space_exists_polynomial`, $x\mapsto f(r(b),x)$ is a
   polynomial. It vanishes on $U$, which contains a box with infinite sides
   (`exists_box_of_isOpen`), so it is zero.

The torus neighborhood in the hypothesis may depend on $x$, since step 1 is
carried out for one $x$ at a time.

## Norm

Write $d_s(b)=\prod_{j\in s}(b^{\alpha_j}-1)$ for a finite set $s$ of walls.
`polynomialNorm_of_walls` proves by induction on $s$ the following. Suppose
every wall in $s$ is nonzero on $T$, each $f_k$ lies in the space, and for $b$
near one in $T$ and all $x$
$$\|f(b,x)\|=|u(b)\,d_s(b)|\,W(b,x).$$
Then $W(b,x)=\|g(b,x)\|$ for $b$ near one in $T$ and all $x$, for some vector
$g$ in the space. The norm on vectors is the sup norm.

- Since $F$ is ultrametric and $u$ is continuous at one with $u(1)\ne0$,
  $|u(b)|=|u(1)|$ near one: there $|u(b)-u(1)|<|u(1)|$, and triangles are
  isosceles (`IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm`).
- For $s=\emptyset$ take $g=u(1)^{-1}f$.
- For $s=\{j\}\cup s'$ with $j\notin s'$, fix $x\in U$ with upper bound $B$.
  Then $|f_k(b,x)|\le|u(1)|\,B\,|d_s(b)|$ for $b$ near one in $T$. Both sides
  are continuous on the torus. The set where the inequality holds is closed
  and contains $V\cap T$ for an open neighborhood $V$ of one, so it contains
  $V\subseteq\overline{V\cap T}$ because $T$ is dense. Where $b^{\alpha_j}=1$
  the right side vanishes, so $f_k(b,x)=0$ for $b$ near one on this wall.
  `wallDivision` gives $f_k=(b^{\alpha_j}-1)\,g_k$ with $g_k$ in the space.
  On $T$ the factor $|b^{\alpha_j}-1|$ is nonzero and cancels, giving
  $\|g(b,x)\|=|u(b)\,d_{s'}(b)|\,W(b,x)$. The induction hypothesis applies to
  $g$.

`polynomialNorm` applies this with $s$ the set of all walls, since
`walls α` is the product over all $j$. For the central value,
$b\mapsto\|g(b,x_0)\|$ is continuous. The filter of neighborhoods of one
within $T$ is nontrivial because $T$ is dense, and the lower bound holds
eventually along it. Hence $\|g(1,x_0)\|\ge c>0$ and some coordinate
$g_k(1,x_0)$ is nonzero. The upper bounds are used at every $x\in U$, the
lower bound only at $x_0$. The ultrametric hypothesis is used only for the
local constancy of $|u|$.
