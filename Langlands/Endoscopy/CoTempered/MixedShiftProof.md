# The component comparison of Lemma 7.6.2

`Langlands.Endoscopy.CoTempered.mixedShift` proves [MixedShiftStatement](MixedShift.md) (module `MixedShift`), the comparison of Lemma 7.6.2 in §7.6 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups* (arXiv:2410.13504v3; Lemma 7.6.2 and its proof on p. 135), and with it the final step of case (c) of the induction for (⋆) (pp. 136–137). The auxiliary lemmas are in the namespace `MixedShiftProof`.

Notation: $b$ = `X.block`, $n$ = `X.D.b`, $\rho,d,t,m$ the class, the two endpoint lengths and the bottom multiplicity of the chain `C`, $\varphi_0$ = `X.φ₀`, $\varphi_0'$ = `M.S.param M.σ'` (the parameter of $\sigma_0'$), $\sigma$ = `M.σ`, and $\hat\pi$ = `M.mark.T.dual M.mark.summand`, the Aubert dual of the marked summand. The main lemma `value_eq` says

$$\texttt{M.value} = \langle\hat s_u,\hat\pi'\rangle = \texttt{jacquetSign}\ b\ \rho\ n\ d\ t\cdot\texttt{gen}\ \hat\pi\ b\ n .$$

## Generic lemmas

The section `Generic` restates Lemma 7.1.3 (`Setting.upper_sign`, `Setting.lower_sign` of module `NeighborSign`) for generator values. `gen_of_p` cancels the correction of Lemma 7.1.2 on both sides, using `correction_add_pair`. `gen_upper`, `gen_lower` and `gen_formal` give the three cases: an upper neighbour $e$ given explicitly with its minimality, a lower neighbour $e>0$ when there is no upper one, and the formal length zero for even $n$. `upperNeighbor_eq` and `lowerNeighbor_eq` identify the neighbours.

`chain_gen` follows a chain of $l$ highest derivatives from a block $(b,d)$ with $2l<d$, by induction on $l$ through the fields of `DerivativeSystem.Criterion`. The final representation contains $(b,d-2l)$ with the generator value of $(b,d)$. It keeps every block $(c,e)$ with $c\ne b$ or $e<d-2l$, with its value.

## The smaller parameter

`base_facts` applies `MixedReplacementStatement` to `MixedShift.replacement` with $k=m-2$ ($m\ge2$ by `m_two`, since $m>1$ is even). It uses the conjuncts on blocks, on the blocks kept below $t$, and on the diagonal correction:

$$\varphi_0' + \big((m-1)\cdot(\rho,d) + (\rho,t)\big) = \varphi_0 + [\,d>2\,]\,(m-2)\cdot(\rho,d-2).$$

From this, `lower_mem` (the condition `C.lower` of case (c)) and the chain conditions:

* `sub`: every block of $\varphi_0'$ is a block of $\varphi_0$;
* `sup`: a block of $\varphi_0$ is a block of $\varphi_0'$ unless it is $(\rho,d)$ or $(\rho,t)$;
* `keep`: $(\rho,e)\in\varphi_0'$ for $d\le e<t$, $e\equiv d$;
* `lower_mem'`: $(\rho,d-2)\in\varphi_0'$ if $d>2$;
* `top_not`, `above_not`: $(\rho,e)\notin\varphi_0'$ for $e\ge t$, $e\equiv d$. At $e=t$ this counts multiplicities: the multiplicity $1$ of $(\rho,t)$ for $t>d$ (`C.single`), and $m$ for $t=d$.

`parity_b` and `parity_ρ` take the parity of the blocks over $b$ from the setting of `M.mark`. If $b=\rho$, then $n\equiv d$.

## Generator values

* `gen_eq`, `gen_shift` evaluate `M.gen'` (the function `shifted`): $\texttt{gen}\ \sigma_0'\ c\ e = \texttt{gen}\ \sigma\ c\ e$ outside the shifted range, and $\texttt{gen}\ \sigma_0'\ \rho\ e = \texttt{gen}\ \sigma\ \rho\ (e+2)$ for $d\le e$, $e+2\le t$, $e\equiv d$.
* `gen_neg` turns `C.signs` into $\texttt{gen}\ \sigma\ \rho\ l = -\texttt{gen}\ \sigma\ \rho\ (l-2)$ for $d<l\le t$, through `M.values` and `correction_sub_two`.
* `gen_two` and `gen_bottom` turn the sign condition of case (c) into $\texttt{gen}\ \sigma\ \rho\ 2=-1$ when $d=2$, and into $\texttt{gen}\ \sigma\ \rho\ d = -\texttt{gen}\ \sigma\ \rho\ (d-2)$ when $d>2$.

## The two applications of Lemma 7.1.3

For $\hat\pi$, `hat_restrict`, `hat_upper`, `hat_lower` and `hat_formal` apply the generic lemmas to the setting `M.mark.T` with its inputs `M.mark.inputs`, and rewrite by `M.mark.blocks`, `label`, `length` and `atBase`.

For $\tau$ (the tempered label of $\hat\pi'$), `tauSetting` is the setting over $\varphi_0'$ and $\sigma_0'$ with the single summand $\tau$ (`M.paramτ`, `M.restrict`), the values defined by Lemma 7.1.2, and positivity and parity from `sub`. `tau_inputs` builds its `Setting.Inputs` from `M.upper` and `M.lower`. Outside the endpoint case, or when there is an upper neighbour, `M.lower` applies. When there is a block over $b$, or $n$ is even, the field `branch` is vacuous. `tau_upper`, `tau_lower` and `tau_formal` are the resulting evaluations of $\texttt{gen}\ \tau\ b\ n$.

## Proof of `value_eq`

1. **Endpoint**, $b=\rho$, $t=d\le n$. Here `jacquetSign` is $1$. `M.endpoint` gives a chain of $(n-d)/2$ derivatives from $(\rho,n)$ to some $\tau'$ whose derivative at $d$ vanishes. By `chain_gen`, $\texttt{gen}\ \tau'\ \rho\ d = \texttt{gen}\ \tau\ \rho\ n$, and $(\rho,d-2)$ keeps its value $\texttt{gen}\ \sigma\ \rho\ (d-2)$. Then `deriv_eq_none_iff` gives $\texttt{gen}\ \tau\ \rho\ n=-1=\texttt{gen}\ \sigma\ \rho\ 2$ if $d=2$. If $d>2$, it gives $\texttt{gen}\ \tau\ \rho\ n\ne\texttt{gen}\ \sigma\ \rho\ (d-2)$, hence (both values square to one) $\texttt{gen}\ \tau\ \rho\ n=\texttt{gen}\ \sigma\ \rho\ d$ by `gen_bottom`. On the side of $\hat\pi$, all blocks over $\rho$ in $\varphi_0$ have length at most $d$ (`C.absent` and parity). So $\texttt{gen}\ \hat\pi\ \rho\ n = \texttt{gen}\ \sigma\ \rho\ d$, by restriction if $n=d$ and by `hat_lower` with lower neighbour $d$ if $n>d$.
2. **$(b,n)\in\varphi_0'$**. Then $\texttt{gen}\ \tau\ b\ n=\texttt{gen}\ \sigma_0'\ b\ n$. If $b=\rho$, $d\le n<t$, $n\equiv d$ (`jacquetSign` $=-1$), then `gen_shift` and `gen_neg` give $\texttt{gen}\ \sigma\ \rho\ (n+2) = -\texttt{gen}\ \sigma\ \rho\ n$. Otherwise `gen_eq` gives $\texttt{gen}\ \sigma\ b\ n$. In both cases $(b,n)\in\varphi_0$ and $\texttt{gen}\ \hat\pi\ b\ n=\texttt{gen}\ \sigma\ b\ n$.
3. **$(b,n)\notin\varphi_0'$**, not the endpoint case. By `keep`, `jacquetSign` is $1$.
   * With an upper neighbour $e$ in $\varphi_0'$: if $b\ne\rho$, the blocks over $b$ agree in $\varphi_0$ and $\varphi_0'$, and so do their values. If $b=\rho$, then $n<d$ (by `keep` and `above_not`), so $d>2$ and $e\le d-2$. Below $d$ the blocks over $\rho$ agree, and so do their values. In both cases `tau_upper` and `hat_upper` give the same value.
   * Without one: for odd $n$ and no block over $b$ in $\varphi_0'$, this is `M.choice`. Otherwise, if $b\ne\rho$, `tau_lower` and `hat_lower` (or `tau_formal` and `hat_formal`) agree as above. If $b=\rho$, then $d<t\le n$. `tau_lower` with lower neighbour $t-2$ and `gen_shift` give $\texttt{gen}\ \sigma\ \rho\ t$. This is $\texttt{gen}\ \hat\pi\ \rho\ n$ by restriction if $n=t$, and by `hat_lower` with lower neighbour $t$ if $n>t$.

## Proof of `mixedShift`

Write $c$ = `correction X.φ₀ b n` and $g=\texttt{gen}\ \hat\pi\ b\ n$. By `M.mark.marked`, Lemma 7.1.2 of the setting and `correction_add_pair`, $\langle s_u,\pi\rangle = $ `X.D.ambientValue` $= c\,g$. By the last conjunct of `MixedReplacementStatement` (with `parity_ρ`), `M.rankSign` $= c$. The values $c$, $g$ and `jacquetSign` square to one. The hypothesis says that $c$ times the mixed cross ratio extends with value `D'.ambientValue / M.value`. Multiplying by $c$, the cross ratio extends with value

$$c\cdot\frac{\langle s_u,\pi'\rangle}{\texttt{jacquetSign}\cdot g} = \texttt{jacquetSign}\cdot\frac{\langle s_u,\pi'\rangle}{c\,g},$$

which is the first conclusion. For the second, `MixedGammaStatement` writes the ratio of $X$ as `jacquetProduct` times the ratio of $D'$ times the cross ratio. `JacquetZetaStatement` makes `jacquetProduct` extend with value `jacquetSign`. With $D'.b = X.D.b$, the equal residual values and $\langle s_u,\pi'\rangle^2 = \langle s_u,\pi\rangle^2 = 1$, the product of the three values is the value required by (⋆) for $X$, at either parity of $n$.
