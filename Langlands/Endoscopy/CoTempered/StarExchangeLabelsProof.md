# Reading Weil labels and lengths from the swapped trace

`starExchangeLabels` proves [StarExchangeLabelsStatement](StarExchangeLabels.md),
the comparison of labels that the Jacquet calculation of AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §§7.1–7.2, uses on the tempered row. The statement page
gives the source locators.

The proof builds a [`StarExchange`](StarSwap.md) whose `swap` field is the
given permutation $\sigma$, so the conclusion `E.swap = σ` holds by
definition. The fields `trace` and `good` are the two fields of the
hypothesis `ExchangesAt B p.residual σ`, and `component` is the hypothesis
`SwapComponent σ d`. The remaining work is the labelling function `name`
with its fields `weil` and `reads`.

Write $b(j)$ for the block of an occurrence $j$ of the residual row and
$b'(k)$ for the block of an occurrence $k$ of the original row. Write
$a_j$ for `B.C.arthurDim` $(b(j))$ and $(W_k,\ell_k)$ for
`L.label d.original k`.

## Matching occurrences

The theorem `swapLabels`, which proves [SwapLabelsStatement](SwapLabels.md),
takes the residual key, the tempered parameter `d.φ`, the permutation, the
relation `d.swapped`, both presentation hypotheses, the exchange and the
linear independence. It returns a bijection $e$ from the residual
occurrences to the original ones with $b'(e(j))=\sigma(b(j))$.
Occurrences may repeat blocks.

## One matched pair

The step `matched` shows that $(W_k,\ell_k)=(\texttt{R.label}\ j,\ a_j)$
whenever $b'(k)=\sigma(b(j))$. Fix $y$ in the ground group and evaluate
the character of the block $b'(k)$ at $(y,1,1)$, both special linear
arguments being the identity. Both realizations are then evaluated at
the Weil element `T.field₀.move y`.

* On the original side, `TemperedBlockLabels.trace_eq` gives
  $\chi_k(\texttt{T.field₀.move}\ y)\cdot\operatorname{tr}\,\texttt{arthurHom}_{\ell_k}(1)$.
  Here $\chi_k$ is the character of the matrix representation `base k`.
  The trace of the identity is $\ell_k$, because $\ell_k>0$ by
  `TemperedBlockLabels.pos`.
* On the residual side, `ExchangesAt.trace` says that the character of
  $\sigma(b)$ at $(y,a,z)$ is the character of $b$ at $(y,z,a)$. With
  $a=z=1$ and $b'(k)=\sigma(b(j))$, the value above is the character of
  $b(j)$ at $(y,1,1)$. `StarCaseRealization.identifies` turns this into
  the trace of `(R.block j).A` at the point
  $((\texttt{T.field₀.move}\ y,1),1)$. The private lemma `StarExchange.restrict` evaluates
  that trace as $\chi'_j\cdot a_j$, where $\chi'_j$ is the character of
  the Weil part `(R.block j).weil`. That lemma uses the field
  `trivialDeligne`, $\varphi_j(1,d)=1$, to identify $\varphi_j(w,1)$ with
  `wdWeil (artinNorm F E) φ_j w`. The `tensor` field (`TensorFormula`)
  gives each entry of `A((w,1),1)` in the product basis as an entry of
  $\varphi_j(w,1)$ times the matching entry of the Arthur matrix
  `GlobalGL.arthurHom` $a_j$ $(1)$. Summing the diagonal entries gives the
  trace of $\varphi_j(w,1)$ times that matrix's trace, which is $a_j$.

The coordinate map `T.field₀.move` is surjective, so
$\ell_k\,\chi_k=a_j\,\chi'_j$ on the whole Weil group.

The private lemma `StarExchange.scaled` concludes from this identity. Take
continuous representations $A,B$ whose Jordan–Hölder multisets
(`weilConstituents`) are $\{\alpha\}$ and $\{\beta\}$, and naturals $m,n$
with $m>0$ and $m\,\chi_A=n\,\chi_B$ pointwise. The exact traces of
$m[A]-n[B]$ then vanish, and `weilExactTrace_separates` gives
$m[A]=n[B]$ as integral coefficient vectors. By `weilConstituents_count`,
the coefficient at $\alpha$ is $m$ on the left. On the right it is $n$ if
$\alpha=\beta$ and $0$ otherwise. Since $m>0$, we get $\alpha=\beta$, and
then $m=n$.

Apply this with $A$ the matrix object of `base k` and $m=\ell_k$, and with
$B$ `(R.block j).weil` and $n=a_j$. The matrix object is continuous:
otherwise `matrixConstituents` would be empty, contradicting
`TemperedBlockLabels.label`, which gives its multiset as
$\{\texttt{R.basis}\ W_k\}$. The multiset of `(R.block j).weil` is
$\{\texttt{R.basis}(\texttt{R.label}\ j)\}$ by `StarCaseRealization.weil`
and `weilConstituents_irreducible`. So
$\texttt{R.basis}\ W_k=\texttt{R.basis}(\texttt{R.label}\ j)$ and
$\ell_k=a_j$. The embedding `R.basis` is injective, so
$W_k=\texttt{R.label}\ j$.

## Assembling the labels

`name` extends $j\mapsto(\texttt{R.label}\ j,\ a_j)$ along
$j\mapsto\sigma(b(j))$ with `Function.extend`. Off the image it takes the
value `(X.block, 1)`, which the statement never uses.

* `weil`: at $\sigma(b(j))$ the extension takes its value at a chosen
  $j'$ with $\sigma(b(j'))=\sigma(b(j))$. By `matched`, both $j$ and $j'$
  are matched with $k=e(j)$. So their values both equal
  `L.label d.original (e j)` and therefore agree. Repeated blocks need no
  injectivity of $b$.
* `reads`: by surjectivity of $e$ every original occurrence is $k=e(j)$.
  Then `L.label d.original k` equals
  $(\texttt{R.label}\ j,\ a_j)=\texttt{name}(\sigma(b(j)))=\texttt{name}(b'(k))$.
