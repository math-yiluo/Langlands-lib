# From a single twisted factor to a match on its cycle: proof

`Langlands.Endoscopy.Tempered.cycleFactorTransfer` proves
[`CycleFactorTransferStatement`](CycleFactorTransferStatement.md) in its seven universe
parameters `b`, `m`, `d`, `a`, `l`, `e` and `g`, for the type exactly as stated there. The
sources (AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, p. 30, Lemma 6.3.1 on pp. 106–107 and Appendix D.2 on pp. 181–182, with
the orientation of simple descent from Kaletha–Mínguez–Shin–White, arXiv:1409.3731) and the
meaning of the hypotheses are on the statement page. The proof uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## Notation

Fix the data of the statement: the families `O` (source, twists $\eta_j$) and `E` (target,
identity twists), the factor $i$, the single group $G$ with Haar measure $\mu$ and
continuous twist $\theta$, the chart $\alpha:H_i\simeq G^{n+1}$, the relation `Single` and
the linear form $S$ on tests of $Y_i$. For a parameter $\gamma$ and a representative $r$
write $\delta_{\gamma,r}$ for `O.point i γ r`, $d(\gamma,r)$ for `O.weight i γ r` and

$$
\beta_{\gamma,r}=\alpha(\delta_{\gamma,r})_0\cdots\alpha(\delta_{\gamma,r})_n
$$

for `(List.ofFn (α (O.point i γ r))).prod`. Write $O^{\eta_i}_{\delta}(f)$ and
$O^{\theta}_{\beta}(\varphi)$ for the twisted orbital integrals `twistedOrbitalIntegral`
with respect to the quotient measures `(O.atPoint i γ r).quotient` and `(Z γ r).quotient`,
$S_O(\gamma,f)$ for `O.factorSum i γ f` and $S_E(\gamma,h)$ for `E.factorSum i γ h`. Let
$P$ be the linear equivalence `Hecke.TestFunction.pullback α.symm.toHomeomorph`, so that
$P f=f\circ\alpha^{-1}$ and $P^{-1}F=F\circ\alpha$. For factor tests
$\psi_0,\dots,\psi_n$ on $G$ write $\otimes_j\psi_j$ for `SchwartzBruhat.piTensor ψ` and
$\psi_0*\cdots*\psi_n$ for `convolutionProduct μ ψ`.

## Linearity of the factor sums

The namespace `CycleFactorTransfer` contains six auxiliary theorems.

- `twistedOrbitFunction_add`, `twistedOrbitFunction_smul` and `twistedOrbitFunction_zero`
  state that the orbit function $q\mapsto f(x^{-1}\delta\,\theta(x))$ on the coset space
  of the twisted centralizer depends linearly on $f$. Each is checked on representatives
  of cosets (`Quotient.inductionOn`), where both sides agree by definition.
- `factorSum_zero`, `factorSum_add` and `factorSum_smul` state, for any
  `L : LeviOrbitFamily Γ μ θ`, that $f\mapsto$ `L.factorSum i γ f` is linear on test
  functions:
  $S_L(\gamma,0)=0$, $S_L(\gamma,f_1+f_2)=S_L(\gamma,f_1)+S_L(\gamma,f_2)$ and
  $S_L(\gamma,c f)=c\,S_L(\gamma,f)$. Expanding the finite sum, each summand is a weight
  times the integral of an orbit function. The orbit function lemmas above rewrite the
  integrand. Additivity of the integral (`integral_add'`) uses the field `L.integrable`,
  which makes the orbit function of every test integrable. Homogeneity uses
  `integral_const_mul`.

These apply both to `O` and to `E`.

## Pure tensors

Let $\psi_0,\dots,\psi_n$ be tests on $G$. Then for every $\gamma$

$$
S_O\big(\gamma,P^{-1}(\otimes_j\psi_j)\big)
  =\sum_r \Delta(\gamma,\beta_{\gamma,r})\,O^{\theta}_{\beta_{\gamma,r}}(\psi_0*\cdots*\psi_n).
$$

Compare the two sums over the representatives $r$ of `O.R i γ` term by term. The weight
identity in `HasSingleTransfer` replaces $d(\gamma,r)$ by $\Delta(\gamma,\beta_{\gamma,r})$.
The function $P^{-1}(\otimes_j\psi_j)$ is $x\mapsto\prod_j\psi_j(\alpha(x)_j)$ by
definition. The theorem `BaseChange.cyclicProductConvolutionOrbitalIntegral_eq` applies with

- the chart $\kappa=\alpha$, the twists $\sigma=\eta_i$ and $\tau=\theta$ with their
  continuity, and the point $\delta_{\gamma,r}$;
- the shift and wrap equations `shift` and `wrap` of `HasSingleTransfer`, which say that
  $\eta_i$ acts in the chart by $(x_0,\dots,x_n)\mapsto(x_1,\dots,x_n,\theta x_0)$;
- the measure-preservation of $\alpha$ from $\nu_i$ to the product measure $\mu^{n+1}$;
- the centralizer measures `(O.atPoint i γ r).center` and `(Z γ r).center`, Haar by
  `HasSingleTransfer` and right invariant by the structure `LeviOrbitMeasure`, their
  compatibility fields `compatible` with the quotient measures, the measure-preservation of
  `cyclicProductCentralizerEquiv` and the closed embedding of the single twisted orbit at
  $\beta_{\gamma,r}$, all from `HasSingleTransfer`;
- the factor functions $\psi_j$, which are continuous (`SchwartzBruhat.continuous`) and
  compactly supported (`SchwartzBruhat.hasCompactSupport`).

It gives
$O^{\eta_i}_{\delta_{\gamma,r}}\big(x\mapsto\prod_j\psi_j(\alpha(x)_j)\big)
=O^{\theta}_{\beta_{\gamma,r}}(\mathrm{splitFiberConvolution}\ \mu\ \psi)$. Finally
`BaseChange.integral_splitProductFiber`, applied at each point of $G$, identifies
`splitFiberConvolution μ ψ` with the convolution product $\psi_0*\cdots*\psi_n$.

## The span

Let $\Sigma$ be the set of pairs $(\otimes_j\psi_j,\,w)$ with
`Single` $(\psi_0*\cdots*\psi_n)$ $w$, whose span is the one in `CycleMatch`. By induction on
the span (`Submodule.span_induction`), every pair $(F,w)$ in it admits a test $h$ on $Y_i$
with $S_O(\gamma,P^{-1}F)=S_E(\gamma,h)$ for every $\gamma$ and $S(h)=w$.

- For $(\otimes_j\psi_j,w)\in\Sigma$, the matching hypothesis of `HasSingleTransfer`,
  applied to $\psi_0*\cdots*\psi_n$ and $w$, gives $h$ with $S(h)=w$ and
  $\sum_r\Delta(\gamma,\beta_{\gamma,r})\,O^{\theta}_{\beta_{\gamma,r}}(\psi_0*\cdots*\psi_n)
  =S_E(\gamma,h)$. Combined with the pure tensor identity this is the claim.
- For the pair $(0,0)$ take $h=0$: $P^{-1}0=0$, both factor sums vanish
  (`factorSum_zero`) and $S(0)=0$.
- For a sum of two pairs with tests $h_1,h_2$ take $h_1+h_2$, and for a multiple $c$ of a
  pair with test $h$ take $c\,h$. Linearity of $P^{-1}$, of both factor sums
  (`factorSum_add`, `factorSum_smul`) and of $S$ gives the claim.

## Conclusion

Let $f$ be a test on $H_i$ with `CycleMatch μ n Single (P f) z`. The span claim applied to
$(P f,z)$ gives $h$ with $S(h)=z$ and $S_O(\gamma,P^{-1}Pf)=S_E(\gamma,h)$ for every
$\gamma$. Since $P^{-1}Pf=f$ (`LinearEquiv.symm_apply_apply`), this is the conclusion of the
statement.

The hypotheses `T2Space`, `LocallyCompactSpace`, `SecondCountableTopology`,
`TotallyDisconnectedSpace` and the Haar property of $\mu$ enter through the instances
required by `CycleMatch`, `convolutionProduct` and the two theorems of `BaseChange` above.
