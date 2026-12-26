# Matching and separating the continued Jacquet values

Module: `Langlands.Endoscopy.Tempered.OuterJacquetTest`.

`Langlands.Endoscopy.Tempered.outerJacquetTest` proves
`Langlands.Endoscopy.Tempered.OuterJacquetTestStatement`. The proof evaluates
both continued Jacquet functionals on one section supported in the open cell.
It uses the open-cell lemmas of `Langlands.Endoscopy.GenericIntertwining.OpenCellComparisonProof`
(`OpenCell.cellFun`, `OpenCell.exists_uniform`, `OpenCell.hasIntegral`) and in
addition records where the section vanishes. That support information gives
the two crossed vanishing identities. The two functionals may come from
independent lines and independent compact models.

Write $\tilde w$ for `C.long`, $N_C$ for `C.domain`, $\mu$ and $\mu'$ for
`C.μ` and `C'.μ`, and $\epsilon$ for `ε.rep`. As in the statement, $\rho(\epsilon)$
is right translation by $\epsilon$ on $I_P(\tau)$ (`P.ind τ ε.rep`),
$L(\epsilon)$ is the left translation `ε.left τ` to the induction from $Q$,
and $I_P(e)$ is `P.map e`.

## Public lemmas (namespace `JacquetTest`)

The four lemmas below hold for a single cell. They also apply to comparisons
on one or several lines.

- `JacquetTest.Values C χ P τ ω Λ K` says that $\Lambda(f)=\mu(N)\,\omega(v)$
  for every section $f$ and every measurable $N\subseteq N_C$ of finite measure
  such that $\tilde w^{-1}N\subseteq K$, $\chi$ is trivial on $N$, and
  $f(\tilde w^{-1}n)$ equals $v$ for $n\in N$ and $0$ for the other $n\in N_C$.
- `JacquetTest.values_of_continuation` takes a Jacquet value
  (`Tempered.JacquetValue`). It returns a compact open subgroup $K\ni\tilde w$
  with $G=PK$ for which `Values` holds. $K$ is the compact model of the
  continuation. `Continues.lifts` gives a $K$-flat family through $f$. For $z$
  in the convergence region, `OpenCell.hasIntegral` computes its Jacquet
  integral as the constant $\mu(N)\,\omega(v)$. `JacquetCell.Continues.eval_zero`
  then identifies the value at $0$ by continuation of this constant. A private
  lemma takes $N=\varnothing$ and $v=0$: $\Lambda$ vanishes on every section that
  vanishes along $\tilde w^{-1}N_C$.
- `JacquetTest.testSection` takes a compact subgroup $K$ with $G=PK$ and an
  open compact $N\subseteq N_C$. It constructs a section $f$ of $I_P(\tau)$ with
  $f(\tilde w^{-1}n)=v$ for $n\in N$ and $0$ for the other $n\in N_C$. If
  moreover $P\le H$, then $f$ vanishes off $H$ (here $U\le H$ and
  $\tilde w\in H$). The section is `OpenCell.cellFun`: it equals
  $\sigma(p)v$ at $p\,\tilde w^{-1}n$ for $n\in N$ and $0$ elsewhere, where
  $\sigma$ is the inflation of $\tau$ twisted by the half modulus. Some open
  subgroup of $P$ fixes $v$ under $\sigma$: intersect an open subgroup fixing
  $v$ (smoothness) with the open kernel of the half modulus. The support
  $P\,\tilde w^{-1}N$ is closed, as the product of the closed $P$ and a compact
  set. With the open embedding of the cell this gives local constancy
  (`OpenCell.cellFun_locally_constant`). `OpenCell.exists_uniform` uses the
  compactness of $K$ and $G=PK$ to make it uniform.
  `Induction.smoothFunctionOf` turns the function into a section. If $P\le H$,
  the support $P\,\tilde w^{-1}N$ lies in $H$, since $\tilde w\in H$ and
  $N\subseteq U\le H$.
- `JacquetTest.nonzero` shows that a Jacquet value $\Lambda$ is nonzero when
  $\omega\neq0$. Choose $v$ with $\omega(v)\ne0$ and let $N$ be the intersection
  of $K\cap N_C$ with the kernel of $\chi$ on $N_C$. Then $N$ is an open subgroup
  of $N_C$, hence closed. It is compact because $N_C$ is closed in $G$ and $K$ is
  compact. So $0<\mu(N)<\infty$, and `testSection` with `Values` gives
  $\Lambda(f)=\mu(N)\,\omega(v)\neq0$.

## Proof of the statement

`values_of_continuation` gives compact models $K\ni\tilde w$ for $\Lambda$ and
$K'\ni\epsilon\tilde w\epsilon^{-1}$ for $\Lambda'$. Let $q:N_C\to N_{C'}$ be
the conjugation isomorphism. Let $N\subseteq N_C$ be the intersection of
$K\cap N_C$, the preimage of $K'$ under $q$, and the kernel of $\chi$ on $N_C$.
As in `nonzero`, $N$ is open and compact with $0<\mu(N)<\infty$. Since $q$
preserves the measures, $\mu'(q(N))=\mu(N)$. Since conjugation by $\epsilon$
preserves the Whittaker datum, $\chi(q(n))=\chi(n)$. Choose $v$ with
$\omega(v)\ne0$ and let $f$ be the section of `testSection` for $K$, $N$ and $v$.

- First cell. $I_P(e)f$ takes the value $e(v)$ on $\tilde w^{-1}N$ and $0$ at
  the other points $\tilde w^{-1}n$. Since $\omega\circ e=\omega$,
  `Values` gives $\Lambda(I_P(e)f)=\mu(N)\,\omega(v)$. This is nonzero.
- Second cell. With $C'.\mathrm{long}=\epsilon\tilde w\epsilon^{-1}$ and
  $q(n)=\epsilon n\epsilon^{-1}$ one has
  $\epsilon^{-1}\,(C'.\mathrm{long})^{-1}q(n)=\tilde w^{-1}n\,\epsilon^{-1}$.
  So the left translation `ε.left` evaluates $\rho(\epsilon)f$ at
  $\tilde w^{-1}n\,\epsilon^{-1}$, and the right translation by $\epsilon$
  returns $f(\tilde w^{-1}n)$ (`Conjugator.left_eval`). By `Values` for
  $\Lambda'$ and $q(N)$,
  $\Lambda'(L(\epsilon)\rho(\epsilon)f)=\mu'(q(N))\,\omega(v)=\mu(N)\,\omega(v)$.
  This proves the matching identity.
- Subgroup case $P\le H$. Here $\tilde w^{-1}n\in H$ for every $n\in N_C$,
  while $\epsilon\notin H$. Hence $\tilde w^{-1}n\,\epsilon$ and
  $\tilde w^{-1}n\,\epsilon^{-1}$ lie outside $H$, and $f$ vanishes there. So
  $I_P(e)\rho(\epsilon)f$ vanishes along the first cell and $L(\epsilon)f$
  along the second. The empty-set case of `Values` gives
  $\Lambda(I_P(e)\rho(\epsilon)f)=0$ and $\Lambda'(L(\epsilon)f)=0$.
