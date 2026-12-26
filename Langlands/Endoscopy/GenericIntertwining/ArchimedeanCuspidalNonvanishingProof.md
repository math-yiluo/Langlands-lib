# Proof of the nonvanishing of continued Jacquet functionals

`Langlands.Endoscopy.GenericIntertwining.SmoothModel.cuspidalJacquetNonvanishing` proves
`Langlands.Endoscopy.GenericIntertwining.SmoothModel.CuspidalJacquetNonvanishing`. Let
$\Omega$ continue the Jacquet integrals in the sense of `EntireJacquet c χ σ ω Ω`. For every
exponent $x$ the proof gives a section $F$ with $\Omega(x)(F)\neq0$. As in the injectivity
argument of Wallach, *Real Reductive Groups II*, §15.4.2, the section is concentrated in the
open cell. Here it is built by averaging over the inducing subgroup, and the nonvanishing of
its Jacquet integral comes from a positivity argument.

Write $k$ for `c.long`, $N_c$ for `c.domain`, $\mu_c$ for `c.μ`, $S$ for `P.inducingSubgroup`,
$\bar N$ for the opposite radical `P.coverNbar (MonoidHom.id G)`, $\iota(g)\in\mathbb A$ for the
image of $g$ under `R.toUnits`, and $\chi(n)$ for $\chi$ of the image of $n\in N_c$ in $U$.
The Jacquet integrand of a section $F$ is
`integrand c χ ω F n` $=\omega(F(n^{-1}k))\,\chi(n)^{-1}$. The functional is called $\ell$ in
the Lean proof, because the file uses the `ContDiff` notation, in which `ω` is a token.

The proof uses the following hypotheses: `GenericCell.opposite` ($c$'s opposite group is
$\bar N$), `GenericCell.continuous` (continuity of $\chi$), unitarity of $\sigma$,
`SmoothWhittaker.continuous` and `SmoothWhittaker.nonzero`, and `EntireJacquet` through
`EntireJacquet.through`. Cuspidality of $P$, the discrete series hypothesis and the
equivariance of $\omega$ are not used.

## The open cell near $k$

`cellChart c h` is the homeomorphism $N_c\to\bar N$, $n\mapsto k^{-1}n^{-1}k$, with inverse
$\bar n\mapsto k\bar n^{-1}k^{-1}$. Both are well defined by `JacquetCell.mem_domain` and
$c.\mathrm{opp}=\bar N$ (`cellChart_mem`, `cellChart_symm_mem`). Composed with the open
embedding `P.oppositeCellMap` $\colon\bar N\to G/S$ (`ParabolicPair.isOpenEmbedding_oppositeCellMap`)
it gives an open embedding $E\colon N_c\to G/S$, $E(n)=k^{-1}n^{-1}kS$. For $s\in S$ the coset
of $k^{-1}(n^{-1}ks)$ is $E(n)$ (`mk_cellChart`).

`exists_cell_nhds`: let $W\subseteq N_c\times S$ be open with $(1,1)\in W$. Then there is an
open $O\ni k$ such that

1. $n^{-1}ks\in O$ implies $(n,s)\in W$;
2. for every compact $T\subseteq O$, the $n$ with $n^{-1}ks\in T$ for some $s$ lie in a compact
   set.

Choose open $W_1\ni1$ in $N_c$ and $W_2'\ni1$ in $G$ with $W_1\times(W_2'\cap S)\subseteq W$.
By continuity of $(n,t)\mapsto k^{-1}nt$ at $(1,k)$, choose open $W_4\ni1$ and $O_2\ni k$ with
$k^{-1}W_4O_2\subseteq W_2'$. Put $O_1=\{g : k^{-1}gS\in E(W_1\cap W_4)\}$, which is open since
$E$ is an open map, and $O=O_1\cap O_2$. If $g=n^{-1}ks\in O$ then $E(n)=k^{-1}gS$, so
$n\in W_1\cap W_4$ by injectivity of $E$. Then $s=k^{-1}ng\in W_2'$, so $(n,s)\in W$. For
compact $T\subseteq O$, the image $K$ of $T$ under $g\mapsto k^{-1}gS$ is compact and lies in
the range of $E$, so $E^{-1}(K)$ is compact. It contains every $n$ with $n^{-1}ks\in T$.

## A section with nonzero Jacquet integral

`exists_integral_ne_zero`: for every exponent $\nu$ there is a section $F$ in
`P.normalizedInductionSmooth σ ν` whose Jacquet integrand is continuous, compactly supported
and has nonzero integral.

Take a smooth vector $v$ with $a=\omega(v)\neq0$ (`SmoothWhittaker.nonzero`). Put
$e(s)=\omega(\rho_\nu(s)v)$, where $\rho_\nu$ is `P.inducingRep σ ν`. It is continuous
(`ParabolicPair.continuous_apply_inducingRep`) with $e(1)=a$. The set
$$W=\{(n,s) : \operatorname{Re}\bigl(\bar a\,e(s)\,\chi(n)^{-1}\bigr)>0\}$$
is open and contains $(1,1)$, where the value is $|a|^2$. Let $O$ be as in `exists_cell_nhds`.
Since $\iota$ is an embedding into $\mathbb A$, $O=\iota^{-1}(V)$ for an open $V\subseteq\mathbb A$.
`exists_contDiff_tsupport_subset` gives a smooth $\varphi\colon\mathbb A\to[0,1]$ with
$\varphi(\iota k)=1$ and compact support inside $V\cap\mathbb A^\times$. With $\mu_S$ a Haar
measure on $S$, let $F$ be `P.averagedSection σ ν μ_S φ v`. It is a smooth section by
`ParabolicPair.averagedSection_mem`, and by `ParabolicPair.apply_averagedSection`
$$\text{integrand}(F)(n)=\Bigl(\int_S\varphi\bigl(\iota(n^{-1}k)\iota(s)\bigr)\,e(s)\,d\mu_S(s)\Bigr)\chi(n)^{-1}.$$

- *Positivity.* By `re_mul_integral_smul_mul`,
  $\operatorname{Re}(\bar a\cdot\text{integrand}(F)(n))=\int_S\varphi(\iota(n^{-1}ks))\,
  \operatorname{Re}(\bar a\,e(s)\chi(n)^{-1})\,d\mu_S$. Where $\varphi(\iota(n^{-1}ks))\neq0$,
  the point $n^{-1}ks$ lies in $T=\iota^{-1}(\operatorname{tsupport}\varphi)\subseteq O$, so
  $(n,s)\in W$. Hence the integrand on $S$ is nonnegative everywhere. At $n=1$ it is continuous,
  compactly supported (`ParabolicPair.hasCompactSupport_weight`) and positive at $s=1$. Since a
  Haar measure is positive on open sets,
  $\operatorname{Re}(\bar a\cdot\text{integrand}(F)(1))>0$
  (`Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero`).
- *Continuity.* $n\mapsto\omega(F(n^{-1}k))$ is continuous by
  `ParabolicPair.continuous_apply_averagedSection`, and $\chi$ is continuous and nonvanishing.
- *Compact support.* If $\text{integrand}(F)(n)\neq0$ then $F(n^{-1}k)\neq0$. By
  `ParabolicPair.exists_of_averagedSection_ne_zero`, $n^{-1}ks\in T$ for some $s$. So $n$ lies
  in the compact set of `exists_cell_nhds` for $T$, which is compact because $T$ is
  (`RealReductiveGroup.isCompact_preimage_coe_toUnits`).

So $n\mapsto\operatorname{Re}(\bar a\cdot\text{integrand}(F)(n))$ is continuous, compactly
supported, nonnegative and positive at $1$. Since $\mu_c$ is a Haar measure,
$\operatorname{Re}\bigl(\bar a\int\text{integrand}(F)\,d\mu_c\bigr)>0$, and the integral is
nonzero.

## Continuation

Fix $x$. `EntireJacquet.through` gives a line $p(z)=x'+zd$ with $p(0)=x$ and a nonempty open
$A$ on which `Continues` holds with domain $\mathbb C$. Take $F$ from `exists_integral_ne_zero`
at $p(0)$ and put $f_z=$ `flatTransport σ (p 0) (p z) F`. This family is flat
(`flatTransport_compact`) and $f_0=F$ (`flatTransport_self`). By `flatTransport_apply`,
$\text{integrand}(f_z)(n)=\exp\bigl((p(0)-p(z))(H(n^{-1}k))\bigr)\,\text{integrand}(F)(n)$ with
$H$ the Iwasawa height, continuous by `ParabolicPair.continuous_iwasawaHeight`. So every
$\text{integrand}(f_z)$ is continuous with compact support, hence integrable. Then
$z\mapsto\int\text{integrand}(f_z)\,d\mu_c$ is entire (`Flat.analytic_jacquet`), and so is
$z\mapsto\Omega(p(z))(f_z)$ (`Continues.analytic`). The two agree on $A$
(`Continues.integral`). By the identity theorem
(`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`) they agree at $z=0$, where
$\Omega(x)(F)=\int\text{integrand}(F)\,d\mu_c\neq0$. Hence $\Omega(x)\neq0$.
