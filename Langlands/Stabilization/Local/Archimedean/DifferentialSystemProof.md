# Uniqueness and multiplication of Arthur’s differential operators

`Langlands.Stabilization.Local.Archimedean.differentialSystem` proves
[`DifferentialSystemStatement`](DifferentialSystem.md). The proof takes a solution of
Arthur’s equations (1) as input. It proves uniqueness on each ambient centre,
identifies the diagonal given its action on orbital integrals, and establishes the
product formula. Existence of the operators and the analytic justification of the
field `detects` lie outside this result.

The source is C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, IX.1.2, printed pp. 983–985, especially (1)–(3) on p. 984
and (4)–(5) on p. 985 (`moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

## Comparing coefficients

Write $I_J^K(f)$ for `S.integral J K f` and $[L,K]$ for `S.between L K`.
Fix $L\le U$. Suppose two families of operators $A_J,B_J$ satisfy

\[
\sum_{J\in[L,K]} A_J\, I_J^K(f) = \sum_{J\in[L,K]} B_J\, I_J^K(f)
\]

for every $K\in[L,U]$ and every test $f$ on $K$. Then $A_U=B_U$
(`DifferentialSystem.eq_of_sum_smul_integral`).

The proof uses well-founded induction on $U$ in the finite partial order of Levi
spaces. At $K=U$, `Finset.add_sum_erase` separates the term indexed by $U$ on
each side. Every remaining $J$ satisfies $L\le J<U$. The hypothesis restricts
to $[L,J]$, so induction gives $A_J=B_J$. Cancelling the equal sums leaves
$A_U I_U^U(f)=B_U I_U^U(f)$ for every $f$. The difference $A_U-B_U$ therefore
annihilates all diagonal orbital integrals, and `S.detects` makes it zero
(`DifferentialSystem.eq_of_smul_integral`). This last step uses precisely the
consequence of the germ argument following (5).

## Uniqueness and the diagonal

For $z$ in the centre of $U$, `S.centre_anti` places the same element of `S.Sym`
in the centre of every $K\in[L,U]$. For two solutions $\delta'$ and $\delta$,
equation (1) expands $I_L^K(zf)$ with coefficients $\delta'^J_L(z)$ and
$\delta^J_L(z)$ respectively. Comparing coefficients gives equality at $U$
(`equationUniqueness`).

For $K=L$, antisymmetry gives $[L,L]=\{L\}$ (`between_self`). Thus (1) reduces
to $I_L^L(zf)=\delta_L^L(z)I_L^L(f)$. If the left side also equals
$d(z)I_L^L(f)$ for all central $z$ and all tests $f$, diagonal detection gives
$\delta_L^L(z)=d(z)$ (`equationDiagonal`). In (2), $d(z)$ is $\partial_{z_T}$.

## Product formula

For $z,z'$ in the centre of $U$, `equationProduct` compares two expansions of
$I_L^K((zz')f)$ for every $K\in[L,U]$. Applying (1) directly gives coefficients
$\delta_L^J(zz')$. Alternatively, write $(zz')f=z(z'f)$ and apply (1) first to
$z$ with test $z'f$, then to $z'$ with test $f$. Distributing each operator
over the inner sum with `Finset.smul_sum` gives

\[
\begin{aligned}
I_L^K((zz')f)
&= \sum_{I\in[L,K]}\sum_{J\in[I,K]}
   \bigl(\delta_L^I(z)\,\delta_I^J(z')\bigr) I_J^K(f) \\
&= \sum_{J\in[L,K]}\left(\sum_{I\in[L,J]}
    \delta_L^I(z)\,\delta_I^J(z')\right) I_J^K(f).
\end{aligned}
\]

The two index sets both describe $L\le I\le J\le K$. The proof uses transitivity
to check both inclusions for `Finset.sum_comm'`, then `Finset.sum_smul` to
collect the coefficient of $I_J^K(f)$. By `mul_smul`, the right factor acts
first. Regrouping leaves this order intact even when `S.Op` is noncommutative.
Coefficient comparison at $U$ now gives (3),

\[
\delta_L^U(zz')=\sum_{I\in[L,U]}\delta_L^I(z)\,\delta_I^U(z').
\]
