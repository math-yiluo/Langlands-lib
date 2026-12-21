# Cancelling the ordinary and stable germ sums

`Langlands.Stabilization.Ordinary.Local.GermCancellationStatement` pairs
two lemmas on finite sums from Arthur, *A stable trace formula III. Proof
of the main theorems*, §3, printed pp. 27–31 and 34–36
(`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).
They compare the **right hand sides** of (3.3) and (3.4), and of
(3.5) plus (3.6) and (3.7), at one fixed test. In each case one can
compose the equality with the corresponding germ expansion.

The variable ranges over `X` with filter `F`. For the application take
strongly ambient-regular arguments approaching the specified semisimple
class at a finite place in $V_{\rm fin}(G,M)$. Equality of germs means
eventual equality along this filter. Each hypothesis concerning a germ
may hold on its own neighborhood. Finiteness of the index sets enters
when passing to one neighborhood for the sum.

## Ordinary difference

In `OrdinaryGermCancellationStatement`, `L` indexes $\mathcal L(M)$,
`m` and `a` denote $M$ and $G$, and $M\ne G$. Write $c_v$ for the
semisimple class and $d_v$ for its stable class. For $l\in\mathcal L(M)$,
`R l` indexes $R_{d_v}(l_v,\zeta_v)$, and `rational` is the subset
$R_{c_v}(M_v,\zeta_v)$ at $M$. The arrays $g,g^E$ are germ representatives,
and $c,c^E$ are the scalar coefficients after evaluation of $I_l$ and
$I_l^{\mathcal E}$ at $f_v$. The conclusion is

$$
 \sum_{l,r}\big(g^E_{l,r}c^E_{l,r}-g_{l,r}c_{l,r}\big)
 =\sum_{r\in R_{c_v}(M_v,\zeta_v)} g_{m,r}(c^E_{m,r}-c_{m,r})
$$

as germs. It uses the following inputs from the calculation on p. 31.

* For $l\ne G$, the germ comparison applies, including at $M$. The
  ordinary $M$ germ is supported on `rational`.
* For $l\ne M,G$, the two coefficients agree. At $G$ they have the common
  value $f_{v,G}(r)$.
* If $c_v$ is noncentral in $G_v$, the top germs agree by descent. When
  $c_v$ is central, `ell` picks out its translates of elliptic unipotent
  indices. Only there is top germ equality required. At the remaining
  indices $c_{a,r}=0$ by the test restriction $f_v\in\mathcal H^0$.

## Stable sum

In `StableGermCancellationStatement`, `D` indexes $\Delta^E_{d_v}(G_v,\zeta_v)$.
Here $d_v$ is the image of $d'_v$ from the auxiliary Levi. `stable` denotes
$\Delta_{d_v}(G_v,\zeta_v)$ and, when central, `ell` indexes the translates
of $\Delta^E_{\rm unip,ell}$. Write $h_d$ for the corresponding top germ
and $t_d=f^E_{v,G}(d)$. Now `L` indexes only proper Levis in $\mathcal L(M)$,
including $M$. For $e\in E(l)=\mathcal E_{M'}(l)$, the third index runs
through $S(l,e)=\Delta_{d'_v}(\widetilde l'_v,\widetilde\zeta'_v)$.
Write $k$ for the lower stable germs, $s$ for the evaluations of $S_l^G$
at this test, and $w_{l,e}=\iota_{M'}(l,l')$. The conclusion is

$$
 \sum_d h_d t_d + \sum_{l,e,r} w_{l,e} k_{l,e,r} s_{l,e,r}
 =\sum_r k_{m,e_0,r}s_{m,e_0,r}
$$

as germs. These are the hypotheses on pp. 35–36 expressed at the indices
where the calculation needs them.

* `maximal` means $M'=M^*$, in which case the test must be unstable.
  For every unstable test the stable part of $t$ vanishes.
* Away from the center, $h_d$ vanishes unless `maximal` and $d$ is stable.
  At the center this restriction is required only on `ell`. For the
  parabolic complement at the center one needs $t_d=0$, the extended
  parabolic vanishing used on p. 36. This consequence of the test
  restriction is an explicit input.
* For $l\ne M$, a principal datum $l'=l^*$ can occur only if `maximal`.
  Off the principal datum $s$ vanishes, and on it $s$ vanishes for an
  unstable test. At $M$ there is just the datum $e_0=M'$ with weight one.

## Scope and induction

All coefficients are in the measure and basis coordinates of the respective
expansions, with complex bilinear pairing. The only extra scalar in the
stable sum is the displayed $\iota$. The lemmas isolate finite summation
from the construction of the weighted orbital integrals. They take as inputs
the scalar consequences of the proper-group comparisons of (1.2), the
larger-Levi comparisons of (1.3), top descent, elliptic unipotent comparison
and the test restrictions. These are separate mathematical requirements.
Neither the original expansions nor these inputs are proved by the
cancellations. There is no hypothesis of equality of all top germs in the
central case, and no comparison required for the remaining $M$ coefficients.
