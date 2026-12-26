# Proof of the uniform polynomial inverse of a filtered displacement

`Langlands.Endoscopy.Weighted.Unramified.filteredInverse` proves
[`FilteredInverseStatement`](FilteredInverse.md). The polynomial inverse is
$d$ steps of the correction iteration described on the statement page, run
with generic data in a polynomial ring. Two inductions along the filtration
then give the two inverse identities. The proof does not use the hypothesis
that $W$ is antitone.

## The correction step over an algebra

Fix the field $F$, the integer $n$ and the polynomial map
$p=(p_1,\dots,p_n)$ with $p_i\in F[x_1,\dots,x_n,y_1,\dots,y_n]$. For a
commutative $F$-algebra $R$, a matrix $A$ over $R$, an element $u\in R$
and vectors $w,v\in R^n$, the module defines

- `disp p A v`, the vector with coordinates $p_i(-Av,v)$, computed with
  `MvPolynomial.aeval`;
- `step p A u w v` $=v+u\cdot\operatorname{adj}(1-A)\,(w-\mathrm{disp}(v))$;
- `approx p A u w k`, the $k$-th iterate of `step p A u w` starting
  from $0$.

The lemmas `map_disp`, `map_step` and `map_approx` show that these
constructions commute with every $F$-algebra map $\varphi:R\to S$, applied
coordinatewise to vectors and entrywise to matrices:
\[
  \varphi\circ\mathrm{approx}(p,A,u,w,k)
  =\mathrm{approx}(p,\varphi(A),\varphi(u),\varphi\circ w,k).
\]
The inputs are `MvPolynomial.comp_aeval` for the polynomial evaluation,
`RingHom.map_mulVec` for the matrix-vector products,
`RingHom.map_adjugate` for the adjugate, and $\varphi(1-A)=1-\varphi(A)$.
The last lemma follows from `map_step` by induction on $k$.

## The polynomial

The variables `Var n` $=((\mathrm{Fin}\,n\times\mathrm{Fin}\,n)\sqcup
\mathrm{Unit})\sqcup\mathrm{Fin}\,n$ are the matrix entries $X_{ij}$, one
variable $U$ for the reciprocal determinant and the target coordinates
$T_j$. The generic data are `genMatrix` $=(X_{ij})$, `genInv` $=U$ and
`genTarget` $=(T_j)$, and the polynomial inverse is
\[
  \texttt{inversePoly}\ p\ d
  =\mathrm{approx}(p,(X_{ij}),U,(T_j),d).
\]
It depends on $p$ and $d$ only, not on any matrix or filtration.

`eval_inversePoly` evaluates it at the point with $X_{ij}\mapsto A_{ij}$,
$U\mapsto c$ and $T_j\mapsto w_j$: the result is
$\mathrm{approx}(p,A,c,w,d)$ over $F$. This is `map_approx` for the
$F$-algebra map `MvPolynomial.aeval` at that point, which sends the generic
data to $A$, $c$ and $w$.

## The two inverse identities

Now let $A$ be a matrix over $F$, $L=1-A$ with $\det L\neq 0$, and
$\Delta(v)=p(-Av,v)$; the algebra displacement `disp p A` is $\Delta$ by
definition. Take $c=(\det L)^{-1}$. By `Matrix.inv_def`,
$c\cdot\operatorname{adj}L=L^{-1}$, so the step over $F$ is
$v\mapsto v+L^{-1}(w-\Delta(v))$. Let $W$ be a filtration as in the
statement.

- `inv_mulVec_mem`: if $L$ maps a subspace $W'$ into itself, then so does
  $L^{-1}$. The restriction of $L$ to $W'$ is an injective endomorphism
  of a finite-dimensional space, hence surjective by
  `LinearMap.injective_iff_surjective`. So each $r\in W'$ is $Ls$ with
  $s\in W'$, and $L^{-1}r=s$.
- `residual_mem`: write $v_k$ for the $k$-th iterate from $0$. Then
  $w-\Delta(v_k)\in W_k$ for every $k$. For $k=0$ this is $W_0=F^n$. If
  $r=w-\Delta(v_k)\in W_k$, then $s=L^{-1}r\in W_k$ by the previous item,
  and the hypothesis on $\Delta$ with $Ls=r$ gives
  \[
    \Delta(v_k+s)-\Delta(v_k)-r=\Delta(v_{k+1})-w\in W_{k+1}.
  \]
- `injective_of_filtration`: if $\Delta(a)=\Delta(b)$, then $b-a\in W_k$
  for every $k$. Indeed, if $s=b-a\in W_k$, the hypothesis on $\Delta$ at
  $a$ gives $-Ls\in W_{k+1}$, and $s=L^{-1}(Ls)\in W_{k+1}$ by
  `inv_mulVec_mem`. With $W_d=0$ this gives $a=b$.

For the theorem, `eval_inversePoly` identifies the evaluated polynomial
$y(w)$ with $v_d$. Since $W_d=0$, `residual_mem` at $k=d$ gives
$\Delta(y(w))=w$, which is the right inverse identity. Applied to
$w=\Delta(v)$ it gives $\Delta(y(\Delta(v)))=\Delta(v)$, and injectivity
of $\Delta$ gives the left inverse identity $y(\Delta(v))=v$.
