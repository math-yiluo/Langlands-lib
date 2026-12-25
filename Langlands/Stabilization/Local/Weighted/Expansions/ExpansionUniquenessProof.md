# Proof of uniqueness by induction on the lattice

`expansionUniqueness` proves
[`ExpansionUniquenessStatement`](ExpansionUniqueness.md) in its full
universe generality (`ExpansionUniquenessStatement.{u,v,w}`). The proof
combines well-founded induction on the finite set of lattices with
`testUniqueness` of [`CoefficientLawsProof`](CoefficientLawsProof.md).

## Source

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), II.3.2
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`;
printed page $p$ is PDF page $p+28$). The passages used are:

* the identification on printed p. 279 of $\mathcal J^{\tilde G_J}_{\tilde M}$
  with the classes $J'\in\mathcal J^{\tilde G}_{\tilde M}$ whose families
  consist of roots of $\tilde G_J$, the independence of $U_{J'}$ from the
  ambient space, and $J$ as the maximal element of
  $\mathcal J^{\tilde G_J}_{\tilde M}$;
* the proposition of II.3.2, conditions (i) and (ii), and the paragraph
  *Preuve de l'unicité*, printed p. 280.

## Normalization

The vector spaces are complex. The notation is that of
[`Coefficient`](Coefficient.md) and [`Lattice`](Lattice.md). The distribution
space $D$ stands for $D_{\mathrm{g\acute eom}}(\mathcal O,\omega)\otimes
\mathrm{Mes}(M(F))^*$. For a lattice $J$, the tests `T J` stand for
$I(\tilde G_J(F),\omega)\otimes\mathrm{Mes}(G_J(F))$, so the Haar lines are
included in $D$ and in the tests and no measure is fixed separately. The
pairing `r J` evaluates the induced distribution on a test, and its
annihilator $N_J$ (`testAnnihilator (r J)`) plays the role of
$\mathrm{Ann}^{\tilde G_J}_{\mathcal O}$. The full lattice $\top$ plays the
role of $\tilde G$ itself.

The analytic part works on the split torus $(F^\times)^I$ over a
nonarchimedean local field $F$ of characteristic zero, with the absolute
value normalized by $|\varpi|_F=q^{-1}$ for a uniformizer $\varpi$ and
residue cardinality $q$. For a class $K$, the coefficient space $U_K$
(`U F S n K`) is spanned by germs at one, modulo Haar-null sets, of the
products $\prod_i\log|\alpha_i(a)-\alpha_i(a)^{-1}|_F$ over the families
$(\alpha_1,\dots,\alpha_n)$ of members of $S$, linearly independent over
$\mathbb R$, with integral span $K$. Two functions are equivalent when
their difference is bounded by $C\,d(a)^r$, for some $r>0$, near one on each
domain $|\alpha(a)-1|_F>c\,d(a)$, $\alpha\in S$, $c>0$. Here $S$ does not
contain $0$, and the radius $d\ge0$ tends to zero at one and is bounded near
one by $B\sum_i|a_i-1|_F$ for some $B>0$. The spaces $U_K$ and the domains
are those of the ambient root set $S$ for every lattice $J$.

## The off-diagonal coefficients

Strict inclusion is well founded on the finite set
$A=\{\top\}\cup\mathcal J(S,n)$, by `Set.Finite.wellFoundedOn`. Fix
$J\in A$ and assume equality for all $(J',K)$ with $J'\in A$ and
$J'<J$. By `mem_classes_rootsIn` of
[`LatticeLawsProof`](LatticeLawsProof.md), every class $K$ of the subsystem
$S\cap J$ is a class of $S$ with $K\le J$, and it is a class of its own
subsystem $S\cap K$. If $K<J$, the induction hypothesis at $K$ gives
$x_{K,K}=y_{K,K}$. Composing with the common projection of hypothesis (i),
$N_K\subseteq N_J$, gives $x_{J,K}=y_{J,K}$.

## The diagonal coefficient

It remains to treat $K=J$, when $J$ is a class of $S\cap J$. Fix a
distribution $\gamma$ and a test $t$. Separate the diagonal summand from
each sum in the expansion (ii) at $J$ (`Finset.sum_erase_add`). The sums over
the remaining classes agree by the previous paragraph. Write $k$ for a
representative of the common germ formed by $z_J(\gamma,t)$ and this sum.
If $g,h$ are the representatives in the two expansions of $f_J(\gamma,t)$,
then $g-k$ and $h-k$ represent the two diagonal terms. Their difference is
$(g+f)-(f+h)$, and the estimates for $g\sim f$ and $f\sim h$ add
(`Equivalent.symm`, `Equivalent.add`), so the two diagonal germs are
equivalent. No estimate on $k$ is needed. This is the private lemma
`isolate`.

Thus for every test $t$ the tested values of $x_{J,J}(\gamma)$ and
$y_{J,J}(\gamma)$ in $U_J$ are equivalent. `testUniqueness`, applied with the
subset $S\subseteq S$ and the lattice $J$, gives
$x_{J,J}(\gamma)=y_{J,J}(\gamma)$ in $U_J\otimes(D/N_J)$. Extensionality in
$\gamma$ gives $x_{J,J}=y_{J,J}$.

## Comparison with the printed proof

The printed proof argues by induction on the dimension of $G$. The terms for
proper Levi spaces $\tilde L\ne\tilde G$ are already determined. In the
statement they form the common term $z$, so the formal proof does not need
this outer induction. For non-maximal $J$, the printed proof determines
$\rho^{\tilde G}_J$ by (i) from $\rho^{\tilde G_J}_J$, which is known because
$G_J$ has smaller dimension. Here this step is the induction on the lattice.
For the maximal $J$ the printed proof expands $\rho^{\tilde G}_J(\gamma,a)$
in a basis $(u_k)$ of $U_J$ and uses II.3.1(3) to recover the distributions
$\gamma_k$ modulo $\mathrm{Ann}^{\tilde G}_{\mathcal O}$. Here
`testUniqueness` takes its place. It uses injectivity of the test pairing
and the germ uniqueness II.3.1(2), and it needs no basis. The formal proof
treats each lattice $J$ of $A$ as its own ambient system with roots $S\cap J$.
Every class of that system lies in $J$, and the diagonal step applies when
$J$ is itself one of these classes, as each class $R_J$ is the maximal
element of $\mathcal J^{\tilde G_J}_{\tilde M}$ on p. 279. The full lattice
$\top$ need not be a class. If it is not, its coefficients are all
off-diagonal.
