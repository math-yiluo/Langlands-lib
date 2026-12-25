# Proof of the integer intervals on restricted root rays

`Langlands.Stabilization.Local.Weighted.rootIntervals` proves
[`RootIntervals`](RootIntervalsStatement.md), the Euclidean form of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.8(4), printed p. 206.

Notation: $E$ is a finite-dimensional real inner product space, $R\subset E$
a root set (`IsRootSet`: finite, without $0$, stable under the reflections
$s_\gamma$, with integral Cartan numbers $2\langle\delta,\gamma\rangle/\langle\gamma,\gamma\rangle$),
$a=$ `leviSpaceOf R h₀` a Levi flat, $p\colon E\to a$ the orthogonal
projection (`restrictedRoot a`), and $T=p(R)\setminus\{0\}$.

The proof has two parts. The first is about an arbitrary finite set $T$ of
nonzero vectors in a real inner product space $V$ with the subtraction
property

$$(\ast)\qquad \alpha,\beta\in T,\ \alpha\ne\beta,\ \langle\alpha,\beta\rangle>0
\implies \alpha-\beta\in T .$$

The second shows that the nonzero projected roots satisfy $(\ast)$, are stable
under negation, and in relative rank one lie on a line. The theorem then
follows from the first part with $V=a$.

## Finite sets with the subtraction property

Call $\beta\in T$ *minimal* if $s\beta\notin T$ for every $0<s<1$.

- `exists_nat_eq_of_smul_mem`: if $\beta$ is minimal and $t\beta\in T$ with
  $t>0$, then $t$ is a positive integer. Induction on an integer bound
  $k\ge t$: if $t<1$ minimality is contradicted, if $t=1$ we are done, and if
  $t>1$ then $t\beta\ne\beta$ and $\langle t\beta,\beta\rangle>0$, so
  $(t-1)\beta\in T$ by $(\ast)$ and the induction hypothesis applies.
- `natCast_smul_mem_of_le`: if $\beta\in T$ and $N\beta\in T$, then
  $n\beta\in T$ for $1\le n\le N$, by subtracting $\beta$ repeatedly with
  $(\ast)$.
- `exists_minimal_of_mem`: every $\gamma\in T$ is $n\beta$ with $n\ge1$ and
  $\beta$ minimal. Take $\beta$ of least norm among the members of $T$ on the
  open ray of $\gamma$; it is minimal, and
  `exists_nat_eq_of_smul_mem` gives the integer.
- `eq_of_minimal_of_eq_smul`: two minimal members on the same open ray are
  equal, because $\beta_1=c\beta_2$ with $c<1$ or $c>1$ would contradict the
  minimality of $\beta_2$ or of $\beta_1$.
- `mem_indivisibleRoots_iff`: the members of `indivisibleRoots T` (those not
  of the form $n\beta'$ with $n>1$ and $\beta'\in T$) are exactly the minimal
  members. A minimal member is not $n\beta'$ with $n>1$, since then
  $n^{-1}\beta$ would lie in $T$. Conversely, write an indivisible $\beta$ as
  $n\beta'$ with $\beta'$ minimal; indivisibility forces $n=1$.
- `indivisibleSystem_of_sub_mem`: `IndivisibleSystem T (indivisibleRoots T)`.
  Existence of the indivisible root below $\gamma$ is
  `exists_minimal_of_mem`. For uniqueness, $\gamma=n\beta=m\beta'$ gives
  $\beta'=(n/m)\beta$, and `eq_of_minimal_of_eq_smul` applies.
- `existsUnique_interval_of_sub_mem`: for indivisible $\beta$, let $\gamma_0$
  be the member of $T$ on the ray of $\beta$ maximizing
  $\langle\cdot,\beta\rangle$. By `exists_nat_eq_of_smul_mem` it equals
  $N\beta$, and the members of $T$ on the ray are the $n\beta$ with
  $1\le n\le N$. Every member on the ray is an integer multiple $n\beta$, and
  $n\le N$ by maximality. Conversely, `natCast_smul_mem_of_le` gives
  $n\beta\in T$. Two admissible bounds $N,N'$ satisfy $N\le N'$ and
  $N'\le N$, because $N\beta$ and $N'\beta$ lie in $T$ on the ray.
- `rankOne_of_sub_mem`: suppose further that $T$ is nonempty, stable under
  negation, and any two members are proportional. Take a minimal $\beta$
  (`exists_minimal_of_mem`). Then $-\beta$ is minimal too. Every member is
  $c\beta$ with $c\ne0$, so lies on the ray of $\beta$ or of $-\beta$. Hence
  the indivisible members are $\beta$ and $-\beta$
  (`eq_of_minimal_of_eq_smul`). With $N$ from
  `existsUnique_interval_of_sub_mem` and negation, $T$ consists of
  $\pm\beta,\dots,\pm N\beta$. Any other bound $N'$ for this description also
  describes the ray of $\beta$, because $t\beta=-n\beta$ is impossible for
  $t>0$. So $N'=N$ by the uniqueness on that ray.

## Projected roots

- `inner_sum_restrictedRoot_fibre_eq_zero`: let $F_\beta=\{\delta\in R : p(\delta)=\beta\}$ and
  let $\gamma\in R$ with $\langle\gamma,h_0\rangle=0$. Then $p(\gamma)=0$, so
  the reflection $s_\gamma$, an involution of $R$, maps $F_\beta$ to itself.
  Since $\langle s_\gamma\delta,\gamma\rangle=-\langle\delta,\gamma\rangle$,
  the sum $\sum_{\delta\in F_\beta}\langle\gamma,\delta\rangle$ equals its own
  negative, hence vanishes.
- `sum_restrictedRoot_fibre_mem`: so $\sum F_\beta$ is orthogonal to every root vanishing
  at $h_0$, i.e. lies in $a$ (`mem_leviSpaceOf_iff`).
- `sum_restrictedRoot_fibre_eq`: projecting, $\sum F_\beta=p(\sum F_\beta)=|F_\beta|\,\beta$.
- `sub_mem_restrictedRoots`: let $\alpha\ne\beta$ be nonzero projected roots
  with $\langle\alpha,\beta\rangle>0$. Then
  $|F_\alpha||F_\beta|\langle\alpha,\beta\rangle=
  \sum_{\gamma\in F_\alpha,\delta\in F_\beta}\langle\gamma,\delta\rangle$ and
  both fibres are nonempty, so some lifts satisfy
  $\langle\gamma,\delta\rangle>0$. They are distinct, so
  `IsRootSet.sub_mem_of_inner_pos` gives $\gamma-\delta\in R$, and
  $p(\gamma-\delta)=\alpha-\beta\ne0$.
- `neg_mem_restrictedRoots`: $-p(\gamma)=p(-\gamma)$ and $-\gamma\in R$
  (`IsRootSet.neg_mem`).
- `exists_eq_smul_of_finrank_eq`: let $z=$ `centralSpace R`, so that
  $z\subseteq a$ (`centralSpace_le_of_isLeviSpace`). If
  $\dim a=\dim z+1$, then $z^\perp\cap a$ has dimension one
  (`Submodule.finrank_add_inf_finrank_orthogonal'`). Every projected root
  lies in it, because $\langle p(\rho),u\rangle=\langle\rho,u\rangle=0$ for
  $u\in z$. So any two projected roots, the second nonzero, are
  proportional.
- `exists_restrictedRoot_ne_zero`: under the same dimension hypothesis some
  projected root is nonzero. Otherwise every root is orthogonal to $a$,
  so $a\subseteq z$, contradicting $\dim a>\dim z$.

## Assembly

`rootIntervals` takes $h_0$ with $a=$ `leviSpaceOf R h₀`. It derives $(\ast)$
for $T$ from `sub_mem_restrictedRoots` and obtains the second and third
clauses from `indivisibleSystem_of_sub_mem` and
`existsUnique_interval_of_sub_mem`. In relative rank one it applies
`rankOne_of_sub_mem`, using `neg_mem_restrictedRoots`,
`exists_eq_smul_of_finrank_eq` and `exists_restrictedRoot_ne_zero`, and
rewrites the membership description of the indivisible roots as the finite
set $\{\beta,-\beta\}$.

The route agrees with the sketch in the statement's page: averaging a fibre
under the reflections in the roots vanishing on $a$ is replaced by summing it,
which gives the same conclusion without dividing.
