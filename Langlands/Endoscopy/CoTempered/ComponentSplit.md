# Periodic transport on the compact model of an orbit

This internal calculation for the fixed grades in the setting of AGIKMS
Appendix B, especially Proposition B.3.2(2a), uses
`Induction.splitStagesCompactEquiv_eval_mk_transport`.

`SplitOrbit` records a continuous split projection $r:G\to L$ with continuous
section $s$, and closed subgroups $H\le P$ of $G$. Here $G$ will itself be
a parabolic and $H$ an orbit stabilizer. We require $\ker r\le P$ and
$s(J)\le H$ for $J=s^{-1}P$. Write $N$ for the kernel of $r|_P:P\to J$
and $I$ for its intersection with $H$. For a complex representation $\sigma$
of $H$, the fibre is $\sigma_I$. On a class $[v]$ the coefficient at
$j\in J$ is $\chi(j)[\sigma(s(j))v]$. The character $\chi$ is the complex
form of `splitKernelHaarRatio`, the ratio of the characters on $I$ and $N$
for conjugation by $s(j)$, in the Library's forward-precomposition convention.

`SplitOrbit.comparison` assumes $G$ is locally compact, Hausdorff and
nonarchimedean, $L$ is a Hausdorff topological group, $\sigma$ is smooth,
and compact subsets of $\ker r$ lie in compact subgroups. For compatible
automorphisms $\alpha,\beta$ of the diagram with $\alpha$ periodic and a
coefficient intertwiner $T$ along $\alpha$, it produces an $L$-equivalence
$$
 E:(\mathrm{c\!\operatorname{-}Ind}_H^G\sigma)_{\ker r}
 \longrightarrow \mathrm{c\!\operatorname{-}Ind}_J^L(\text{coefficient}).
$$
If $f'(\alpha x)=T(f(x))$, then $E([f'])(\beta l)$ is obtained from
$E([f])(l)$ by `value`, which sends $[v]$ to $[Tv]$.

The proof restricts compact containment to $N$ and obtains a compact open
subgroup cover. Thus both $N$ and its closed subgroup $I$ have two-sided Haar
measures. A compatible measure on the left quotient exists and periodicity
makes the induced automorphism measure preserving. The compact induction
comparison and its integral transport formula now apply to these measures.
