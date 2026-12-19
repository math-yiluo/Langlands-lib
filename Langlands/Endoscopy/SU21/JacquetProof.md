# Convergence of the rank-one integrals and the reflected target

`Langlands.Endoscopy.SU21.jacquet` proves
[`JacquetStatement F E`](Jacquet.md) for a quadratic extension $E/F$ of
characteristic-zero nonarchimedean local fields, in independent universes
`u` and `v`, with all the instance hypotheses of the statement. The
assertion is from Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §2.7, printed p. 60 before Proposition 2.7.4 (source
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). The
proof below is a direct majorization argument carried out in the
coordinates of [the normalized model](Induced.md).

Throughout, $|\cdot|_E$ and $|\cdot|_F$ are the residue-normalized absolute
values (`LocalField.residueNormalizedAbsoluteValue`), $\sigma$ is the Galois
conjugation, $E_0$ is the trace-zero line `TraceZero F E`, and
$n(b,c)$, $m(a)$, $\widetilde w$ are the elements `n`, `m`, `w` of
`Langlands.Endoscopy.SU21`. The *pivot* of $n(b,c)$ is its upper right
entry $\rho(b,c)=b\sigma(b)/2+c$ (`pivot`). The section `cell f g b c` is
$f(\widetilde w^{-1}n(b,c)g)$. The hypotheses $|\chi|=|\mu|=1$ enter only
through the bound of Step 4.

## 1. Integrable majorants

**On a local field.** `integrable_max_one_rpow` shows that for every
additive Haar measure on a nonarchimedean local field $K$ and every
$\gamma>1$ the function $\max(1,|x|)^{-\gamma}$ is integrable. Let $q$ be
the residue cardinality and $\varpi$ a uniformizer, so
$|\varpi|=q^{-1}$. If $n$ is least with $|x|\le q^n$, then for $n\ge1$
$|x|>q^{n-1}$, and in all cases
$\max(1,|x|)^{-\gamma}\le q^{\gamma}q^{-\gamma n}$. So the function is
bounded by $\sum_{n\ge0} q^\gamma q^{-\gamma n}\mathbf 1_{\{|x|\le q^n\}}$.
The ball $\{|x|\le q^n\}$ is the preimage of the unit ball under
multiplication by $\varpi^n$, and
[`map_mul_residueAbsolute`](../../BaseChange/WeylHaarScaling.md) gives it
volume $q^n$ times that of the compact unit ball. The lower integral is
therefore at most $q^\gamma\,\mathrm{vol}(\{|x|\le1\})\sum_n
(q^{1-\gamma})^n<\infty$. The same scaling theorem gives
`integral_comp_mul_left`:
$\int G(ux)\,dx=|u|^{-1}\int G(x)\,dx$ for $u\ne0$.

**On the trace-zero line.** Fix $0\ne\delta\in E_0$
(`exists_ne_zero_add_conjugation_eq_zero`). The additive homeomorphism
`lineMapEquiv` $t\mapsto t\delta$ from $F$ onto $E_0$ makes $E_0$ locally
compact and second countable. The pushforward $\nu$ of an additive Haar
measure $dy$ on $E_0$ along its inverse is an additive Haar measure on $F$,
and $dy$ is the pushforward of $\nu$ along $t\mapsto t\delta$
(`exists_line_transport`); so integrals over $E_0$ become integrals over
$F$. For $t\in F$,
$|t|_E=|N_{E/F}(t)|_F=|t|_F^2$ by
[`residueNormalizedAbsoluteValue_norm`](../../BaseChange/TwistedLocalDescent/DiscriminantWeight.md).
Hence, with $m=\min(1,|\delta|_E)$,
$\max(1,|t\delta|_E)^{-\gamma}\le m^{-\gamma}\max(1,|t|_F)^{-2\gamma}$, and
`integrable_line` concludes that $\max(1,|y|_E)^{-\gamma}$ is integrable on
$E_0$ for $\gamma>1/2$. Similarly `integral_comp_lineMap` gives
$\int G(ry)\,dy=|r|_F^{-1}\int G(y)\,dy$ for $0\ne r\in F$.

## 2. The pivot controls both coordinates

`abs_conjugation` proves $|\sigma x|_E=|x|_E$, from the norm formula above
and the invariance of the norm under the conjugation. Since
$\rho+\sigma(\rho)=b\sigma(b)$ and $\rho-\sigma(\rho)=2c$, the
ultrametric inequality gives $|b|_E^2\le|\rho|_E$ and
$|2|_E|c|_E\le|\rho|_E$. With $|2|_E\le1$ this yields
`sq_le_rho`: $\max(1,|b|)^2\le\max(1,|\rho|)$, and `line_le_rho`:
$|2|\max(1,|c|)\le\max(1,|\rho|)$.

## 3. Group identities

All are checked on the $3\times3$ matrices. `cell_factor` is the open-cell
factorization: if $A=\rho(x,y)$ is a unit, then
$$\widetilde w^{-1}n(x,y)g=m(\sigma(A)^{-1})\,n\!\Big(-\tfrac{x\sigma(A)}{A},-y\Big)
\cdot\widetilde w^{-1}n\Big(-\tfrac{x}{A},\ \mathrm{skewPart}\big(-\tfrac{y}{A\sigma(A)}\big)\Big)\widetilde w^{-1}g .$$
It follows from the factorization of the lower unipotent matrix
$\widetilde w^{-1}n(x,y)\widetilde w^{-1}$ (`factorization`, using
$\widetilde w^{-2}=1$), whose last factor has pivot $A^{-1}$. The file also
proves $n(0,0)=1$ (`n_zero`), $n(b,c)^{-1}=n(-b,-c)$ (`n_inv`),
$\widetilde w^{-1}m(a)=m(\sigma(a)^{-1})\widetilde w^{-1}$ (`w_mul_m`), and,
for $r\in F$ with $r\,a\sigma(a)=1$,
$n(x,y)m(a)=m(a)\,n(\sigma(a)a^{-2}x,\ ry)$ (`n_mul_m`, where $ry$ is
`lineMap y r`).

## 4. The basic estimate

`continuous_n` shows that $(b,c)\mapsto n(b,c)$ is continuous into the
group (its matrix entries are polynomial in $b,\sigma b,c$, and the inverse
is $n(-b,-c)$). `cover` produces, for each $g$, a compact set $C$ such that
for all $(x,y)$ either $\widetilde w^{-1}n(x,y)g\in C$ and $|\rho|<1$, or
$|\rho|\ge1$ and $\widetilde w^{-1}n(x,y)g=m(t)n(b,c)h$ with $h\in C$ and
$|t|=|\rho|^{-1}$. Here $C$ is the union of the images of the compact set
$\{|x|\le1\}\times\{|y|\le|2|^{-1}\}$ under the continuous maps
$(x,y)\mapsto\widetilde w^{-1}n(x,y)g$ and
$(x,y)\mapsto\widetilde w^{-1}n(x,y)\widetilde w^{-1}g$. When $|\rho|<1$,
Step 2 puts $(x,y)$ in that set; when $|\rho|\ge1$, `cell_factor` with
$t=\sigma(A)^{-1}$ applies, and Step 2 with $|A|=|\rho|\ge1$ puts the two
coordinates of the last factor in that set.

A smooth section is continuous, hence bounded by some $M$ on $C$. In the
second case the transformation law of $I(s,\chi,\mu)$, the unitarity of
$\chi,\mu$ and `norm_absPower` ($|\,|t|^z|=|t|^{\operatorname{Re}z}$)
give $|f(m(t)n(b,c)h)|=|\rho|^{-(\operatorname{Re}s+1)}|f(h)|$. So
`norm_cell_le` gives, for all $(x,y)$,
$$|f(\widetilde w^{-1}n(x,y)g)|\le M\max(1,|\rho(x,y)|)^{-(\operatorname{Re}s+1)}.$$

## 5. Convergence

`integrable_cell_line`: for $\operatorname{Re}s>-1/2$, by `line_le_rho`
the integrand in $c$ is bounded by
$M|2|^{-(\operatorname{Re}s+1)}\max(1,|c|)^{-(\operatorname{Re}s+1)}$,
which is integrable on $E_0$ since $\operatorname{Re}s+1>1/2$. The
integrand is continuous, hence measurable.

`integrable_cell_prod`: for $\operatorname{Re}s>0$ put
$\gamma=(\operatorname{Re}s+1)/2$ and split
$\max(1,|\rho|)^{-2\gamma}$ into two factors. By `sq_le_rho` and
`line_le_rho` the integrand is bounded by
$M|2|^{-\gamma}\max(1,|b|)^{-2\gamma}\max(1,|c|)^{-\gamma}$, a product of
an integrable function on $E$ ($2\gamma>1$) and one on $E_0$
($\gamma>1/2$), hence integrable for the product measure
(`Integrable.mul_prod`).

## 6. The intertwining map

**Smoothness.** `eventually_mul_right_eq` shows that a locally constant
function on a topological group is right-invariant on a compact set by
all elements of some neighbourhood of $1$ (compactness and continuity of
multiplication). Applied to $C$ from `cover`, and transported through the
transformation law in the second case of `cover`,
`eventually_cell_mul_eq` gives a neighbourhood $U$ of $1$ with
$f(\widetilde w^{-1}n(x,y)gk)=f(\widetilde w^{-1}n(x,y)g)$ for all $k\in U$
and all $(x,y)$. Hence `intertwine dx dy f` is locally constant
(`isLocallyConstant_intertwine`).

**Transformation law.** Let $a\in E^\times$, $u=\sigma(a)/a^2$ and
$r=(a\sigma(a))^{-1}\in F$, written as the inverse of half the trace of
$a\sigma(a)$. By `n_mul_m`, `w_mul_m`, `n_mul` and `n_zero`,
$$\widetilde w^{-1}n(x,y)\,m(a)n(b_0,c_0)g
=m(\sigma(a)^{-1})\,n(0,0)\,\widetilde w^{-1}n\big(ux+b_0,\ ry+c_0+\mathrm{skew}(ux,b_0)\big)g,$$
so the integrand at $m(a)n(b_0,c_0)g$ is $K$ times the integrand at $g$
in the new coordinates, with
$K=\chi(\sigma(a)^{-1})\,\mu(\mathrm{ratio}(\sigma(a)^{-1})^{-1})\,|\sigma(a)^{-1}|^{s+1}$.
The substitutions $y\mapsto ry$ plus a translation in $E_0$, and
$x\mapsto ux+b_0$ in $E$, contribute $|r|_F^{-1}=|a|_E$ and
$|u|_E^{-1}=|a|_E$. Using $\mathrm{ratio}(\sigma(a)^{-1})=\mathrm{ratio}(a)$,
${}^c\chi^{-1}(a)=\chi(\sigma(a)^{-1})$ (`reflected`), and
$|\sigma(a)^{-1}|^{s+1}|a|^2=|a|^{-s+1}$, `intertwine_law` gives
$$J f(m(a)n(b_0,c_0)g)={}^c\chi^{-1}(a)\,\mu(\mathrm{ratio}(a)^{-1})\,|a|^{-s+1}\,Jf(g),$$
which is the law of $I(-s,{}^c\chi^{-1},\mu)$. These two changes of
variables hold for every section; this step uses no convergence.

**Linearity.** Additivity of the inner integrals uses
`integrable_cell_line`; additivity of the outer integral uses the
integrability of $b\mapsto\int f(\widetilde w^{-1}n(b,c)g)\,dc$, which
follows from `integrable_cell_prod` (`Integrable.integral_prod_left`).
Homogeneity is `integral_const_mul`. This gives the linear map
$J:I(s,\chi,\mu)\to I(-s,{}^c\chi^{-1},\mu)$ with $(Jf)=$
`intertwine dx dy f`.

## 7. The Whittaker functional

`whittaker_eq` rewrites the Whittaker integral as
$\int_E\big(\int_{E_0}f(\widetilde w^{-1}n(b,c))\,dc\big)\psi_E(-b)\,db$.
Since $|\psi_E(-b)|=1$, the outer integrand is integrable by the same
consequence of `integrable_cell_prod` at $g=1$
(`integrable_whittaker_outer`), and additivity and homogeneity follow as
for $J$. Nontriviality of $\psi_E$ is not needed for this step.
