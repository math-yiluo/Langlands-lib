# Nonstandard comparison through the covers and reduction of places

`NonstandardReductionStatement` gives two algebraic implications used
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.9.5–9.6, pp. 928–931.

## Proper Levi subgroups

In VII.9.5 the normalized pushforward of VII.4.6, p. 809, involves
$\tau'(M)^{-1}$ on the Levi and $\tau'(M_{\rm SC})^{-1}$ on its cover.
After the Tamagawa calculation on p. 929 these factors are the covolume
of $\mathcal A_{M,\mathbb Z}$ and $1$, respectively. `Cover` uses this
specialization as input. For the two groups let $v_i$ be the covolumes
of the full lattices $\Lambda_i$ in their measured real vector spaces.
The lattices have bases indexed by the omitted simple coroot orbits.
The real isomorphism $j$ transports the measures and sends the first
basis to the second with factors $b(u)$, as in
[NonstandardCovolume](NonstandardCovolume.md).

Let $J$ be transport on the Levi distributions, and $J_{\rm sc}$
transport on the distributions of their simply connected covers.
Assume
\[
 v_1 x=\iota_1\delta_1,\qquad v_2 y=\iota_2\delta_2,\qquad
 J\iota_1=\iota_2 J_{\rm sc},\qquad J_{\rm sc}\delta_1=\delta_2.
\]
Then $c\,Jx=y$ for the global coefficient
$c=n^{-a_{M_2}}|\ker\widehat{j}_n|$ of VII.9.4. The last premise
is the comparison on the covers that MW obtain by induction.

## Returning from \(S\) to \(V\)

`Summand U t` uses $U=S\setminus V$ in the application. It groups
the two tensors $x,x'$ at $S$ into the $U$ and $V$ factors of
VII.9.6 (1), in that order. Write $J=(\bigotimes_v j_v)\otimes k$
for the resulting transport. The hypotheses distinguish two cases.

* For the full Levi, all simple orbits belong to the Levi and $Jx=x'$
  is the comparison at the larger set of places.
* For a proper Levi, `Cover` supplies the normalized pushforwards,
  comparison on the covers and lattice data above.

Each pair has the two splitting formulas, matched tuples and
local comparisons of [NonstandardProducts](NonstandardProducts.md).
Induction of distributions at the retained places satisfies $ti=i'k$.
Take a finite family indexed by $\ell$ with common weights $w_\ell$,
in MW the ratios $|W^{M_\ell}|/|W^G|$ after matching the Levi indices.
Suppose the two vectors at $V$ have the expansions of VII.9.6 (2)
\[
 z=\sum_\ell w_\ell\, C(s_\ell,i_\ell)x_\ell,\qquad
 z'=\sum_\ell w_\ell\, C(s'_\ell,i'_\ell)x'_\ell,
\]
where $C$ is `splittingContract` from [SplittingTransfer](SplittingTransfer.md).
Then $c_\ell J_\ell x_\ell=x'_\ell$ for every pair and $t z=z'$.

These implications allow arbitrary complex modules and common weights.
The application to the geometric coefficients requires the geometric
realizations of the two expansions, the normalized covering identities,
and the analytic and induction inputs described above.
