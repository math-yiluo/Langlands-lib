# Building the positive-degree residual factor: proof

`Langlands.Endoscopy.Tempered.residualAssembly` proves
[`ResidualAssemblyStatement`](ResidualAssemblyStatement.md) in all twelve of its
universe parameters `u v w i g r o a j t m y`, for the type exactly as stated there.
The sources and the meaning of the hypotheses are on the statement page: AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Remark 1.6.2, pp. 22–23, Lemma 6.3.1, pp. 106–107, and §D.2,
pp. 181–182. This page describes the Lean proof.

The module contains two theorems.

* `residualAssembly_of_descent` derives `ResidualAssemblyStatement` from
  [`ResidualDescentStatement`](ResidualDescentStatement.md) and
  [`OuterGenericFiberStatement`](OuterGenericFiberStatement.md), taken as
  hypotheses in the universes in which they are used.
* `residualAssembly` applies it to `residualDescent` and `outerGenericFiber`,
  the theorems proving these two statements.

The auxiliary lemma `cosetTest_val` records that the coset test
`cosetTest H hH r f` takes the value $\tilde f(r^{-1}y)$ at $y$, where
$\tilde f$ is the extension of $f$ by zero (`SchwartzBruhat.extendZero`). It
holds by definition.

## The data of the residual factor

Fix the data of the statement: the key $x$ with $x.G$ the residual index of $M$,
of positive degree and tempered; the component element $s$ and the element
$\epsilon$ with `ResidualComponent B x s ε`; the Haar measure $\nu$ on the identity
subgroup $G_x^\circ$ = `residualGroup B x`; the splittings $S_b$ of the restricted
occurrences; the connected models $\rho_d$, $d \in J$; the tags and labels; and
the Levi coordinate $H$ with $\mu$, $\eta$, $N$, $\psi$, the topological group
isomorphism $\beta : H \to G_x^\circ$ and `axis` $: U \to N$.

The goal is the second alternative of `IsResidualSlot`. It is filled as follows.

* The involution of $G_x^\circ$ is $\theta = \beta\circ\eta\circ\beta^{-1}$, the
  composite `(β.symm.trans η).trans β`. Then $\beta(\eta h) = \theta(\beta h)$
  because $\beta^{-1}(\beta h) = h$. Applying the hypothesis
  $\beta(\eta h) = \epsilon\,\beta(h)\,\epsilon^{-1}$ to $h = \beta^{-1}g$ gives
  $\theta(g) = \epsilon g\epsilon^{-1}$ for every $g \in G_x^\circ$.
* Every tag is attained, so `choose` gives a section $d \mapsto (b_d, k_d)$ with
  $\mathrm{tag}(b_d, k_d) = d$.
* `ResidualDescentStatement` applies to $x$, $s$, $\epsilon$, $\theta$, the
  splittings, the models, the tags and this section. Its hypothesis that the
  pairing is constant on the fibres of the label holds because the packet is
  multiplicity free: `MultiplicityFree` is injectivity of the label, so equal
  labels come from the same occurrence. It gives units $p_d$, extensions $T_d$
  of $\theta$ on $\rho_d$ and a restriction datum $R$, with equivalences
  $e_b : R.I_b \simeq S_b.I$ such that $R.\mathrm{tag}(b,k) =
  \mathrm{some}(\mathrm{tag}(b, e_b k))$, with projection after inclusion the
  identity on every summand, and with
  $$
  \mathrm{residualWeight}_d = \frac1{[G_x:G_x^\circ]}
    \sum_b \sum_{k\in S_b.I} {\bf 1}_{\mathrm{tag}(b,k)=d}.
  $$
  The remaining conclusions of `ResidualDescentStatement` are not needed.

The witnesses are then $x$, $s$, $\epsilon$, the given instances on $G_x^\circ$,
$\nu$, $\beta$, the models $\rho_d$, $p$, $\theta$, $T$, $R$, $U$, $\chi$ and
`axis`. The equations for $x$, the Haar measure, $\mu\circ\beta^{-1} = \nu$, `axis`
and $\psi$, the admissibility of $\rho_d$ and the equivalences
$\pi_d \simeq \rho_d\circ\beta$ are hypotheses of the statement.

* Coefficients: the prescribed $c_d$ is the right side of the weight formula
  above, so $c_d$ = `residualWeight B x R d`.
* Match: the relation of the statement is by definition `ResidualMatch` at the
  pulled-back test $f\circ\beta^{-1}$.
* Realization: for $d$, take the summand $e_{b_d}^{-1}(k_d)$ of $R$ at $b_d$. Its
  tag is $\mathrm{some}(\mathrm{tag}(b_d,k_d)) = \mathrm{some}(d)$, and projection
  after inclusion is the identity.

## Every residual test has a match

Let $f$ be a test on $G_x^\circ$ and let $\varphi$ be the coset test
`cosetTest (residualGroup B x) _ ε f`, the extension of $f$ by zero translated to
the left coset $\epsilon G_x^\circ$. It satisfies `Support` at $s$. The condition
concerns only the even orthogonal row; there `ResidualComponent` gives an element
$e \notin G_x^\circ$ with $\epsilon = 1$ if $s \in A^+$ and $\epsilon = e$
otherwise.

* If $s \in A^+$, then $\varphi(y) = \tilde f(y)$ vanishes for $y \notin G_x^\circ$.
* If $s \notin A^+$ and $y \in G_x^\circ$, then $e^{-1}y \notin G_x^\circ$: otherwise
  $e^{-1} = (e^{-1}y)y^{-1} \in G_x^\circ$ and so $e \in G_x^\circ$. Hence
  $\varphi(y) = \tilde f(e^{-1}y) = 0$.

The matching hypothesis gives $n$, with $n = 1$ or $n$ allowed, and tensors
$y_1, \dots, y_n$ with `MatchesSum (D.E x s) φ y`. `ResidualMatch` holds with one
term: coefficient $1$, test $\varphi$, the size $n$ and the tensors $y$. The
coset test equals $1\cdot\varphi$, and the value is
$z = \sum_l \mathrm{value}(y_l)$.

## The two components

* $\epsilon = 1$: the first alternative. The element $s$ is a connected
  representative: on the even orthogonal row, $s \notin A^+$ would give
  $\epsilon = e \notin G_x^\circ$, which contradicts $\epsilon = 1$. The labels are
  the given ones with their strong genericity. If $R.\mathrm{tag}(b,k) =
  \mathrm{some}(d)$, then $d = \mathrm{tag}(b, e_b k)$, and the label hypothesis
  gives $\mathrm{label}_d(s) = $ `B.sign x b s`.
* $\epsilon \ne 1$: the second alternative. The first case of
  `ResidualComponent` has $\epsilon = 1$, so the second case holds: the row is even
  orthogonal, $s \notin A^+$ (otherwise $\epsilon = 1$), and $\epsilon = e$ with
  $e \notin G_x^\circ$ and $e^2 = 1$. The outer hypothesis gives
  $L$, $\xi$ and a surjective $h : L \to U$ compatible with the inclusions and
  characters, with `DetectsOuterGeneric B x D s ε L ξ`. These, the injective
  pairing, the splittings, the tags, the labels with their strong genericity and
  ECR2 at the strictly smaller tempered residual keys are the hypotheses of
  `OuterGenericFiberStatement`. Its second conclusion gives two distinct
  occurrences $a \ne b$ that are exactly those with a nonzero
  $(L,\xi)$-functional, the remaining datum of the alternative.

## Hypotheses used

The pairing signs (`B.Paired x`) enter both upstream statements and the outer
alternative. The zero Arthur element and the positive degree are recorded in the
alternative and passed to `OuterGenericFiberStatement`. Strong genericity is used
in both alternatives, and the outer hypothesis only when $\epsilon \ne 1$.
