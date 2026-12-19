# The SL₂ intertwiner by compact subtraction

`Langlands.Endoscopy.SL2.continuation` proves
[`ContinuationStatement`](SL2Continuation.md) for every p-adic field $F$ and
its supplied topological data. The argument is
`continuation_of_family`, which derives the statement from
[`FamilyStatement`](SL2Family.md) for every quasicharacter of $F^\times$;
`continuation` supplies that hypothesis by
[`Langlands.Endoscopy.SL2.family`](SL2FamilyProof.md), applied to the
field $F$ with the topology, valuation and local-field structure of its
topological data.

Notation: $u(x)$ is `chart x`, $d(a)$ is `sl2Diag a`, $n(b)$ is `sl2Upper b`,
and $f_\varphi$ is `test χ s φ`, all from [the open-cell model](SL2Model.md).
$J$ is `intertwine μ`, $Jf(g)=\int_F f(u(x)g)\,dx$. A section of $I(\chi,s)$
is a function $f$ on $\mathrm{SL}_2(F)$ with
$f(d(a)n(b)g)=\chi(a)|a|^{s+1}f(g)$ and an open right stabilizer
(`IsSection`, characterised by `isSection_iff` in
[the test model](SL2TestModel.md)).

## Covariance of the open-chart integral

The first part of the file works over any nonarchimedean local field $K$
with its Borel σ-algebra and any additive Haar measure.

`chart_mul_diag_upper` is the matrix identity
$u(x)\,d(a)n(b)=d(a^{-1})\,n(0)\,u(a^{-2}x+b)$. For a section $f$ it gives
$f(u(x)d(a)n(b)g)=\chi(a)^{-1}|a|^{-s-1}f(u(a^{-2}x+b)g)$. The substitution
$y=a^{-2}x+b$ multiplies Haar measure by $|a^{-2}|^{-1}=|a|^2$:
`integral_comp_unit_mul` obtains the scaling from
`BaseChange.map_mul_residueAbsolute`, and translation invariance removes $b$.
With `absPower_mul_absPower`, `absPower_inv'` and `absPower_two` this is
`intertwine_covariant`:

$$
Jf(d(a)n(b)g)=\chi^{-1}(a)\,|a|^{1-s}\,Jf(g).
$$

It holds for every $s$ as an identity of Bochner integrals and needs no
convergence hypothesis, since the substitution is a measurable embedding.

## Compact subtraction with abstract data

Fix a quasicharacter $\chi$ satisfying `FamilyStatement`, a holomorphic
family $\kappa$ (`IsFamily χ κ`) with $\kappa_s(1)=1$, a function
$\ell:\mathbb C\to\mathbb C$ and a constant $c$. The definition `subtraction`
is

$$
S(\ell,c,k)f(g)=\ell\int_F\big(f(u(x)g)-f(g)\,k(u(x))\big)\,dx+f(g)\,c .
$$

- `difference_mem`: for a section $f$ of $I(\chi,s)$ and $g$, the function
  $x\mapsto f(u(x)g)-f(g)\kappa_s(u(x))$ is Schwartz–Bruhat. It is the chart
  restriction of the section $f(\cdot\,g)-f(g)\kappa_s$, which vanishes at
  the identity. The first clause of `FamilyStatement` writes this section as
  $f_\varphi$, and `test_chart` gives $f_\varphi(u(x))=\varphi(x)$.
- `subtraction_add`, `subtraction_smul` and `subtraction_translate`:
  additivity on sections, homogeneity and commutation with right translation.
- `integrable_chart` and `subtraction_eq`: if $x\mapsto\kappa_s(u(x))$ is
  integrable and $\ell\int_F\kappa_s(u(x))\,dx=c$, then $x\mapsto f(u(x)g)$
  is integrable and $S(\ell,c,\kappa_s)f=\ell\,Jf$.
- `subtraction_analytic`: for a holomorphic family $f_s$ and entire $\ell$,
  $s\mapsto S(\ell(s),c,\kappa_s)f_s(g)$ is entire. By the fourth clause of
  `FamilyStatement`, `IsFamily.sub` and `IsFamily.const_smul`, the
  differences $f_s(\cdot\,g)-f_s(g)\kappa_s$ form a holomorphic family
  vanishing at the identity. The last clause expands its chart restriction
  as $\sum_i a_i(s)\varphi_i(x)$ with entire $a_i$ and fixed tests
  $\varphi_i$, so the integral is $\sum_i a_i(s)\int_F\varphi_i$.
- `subtraction_isSection`: assume $\ell$ entire and, for $\Re s>0$, the
  convergence and the value of the previous item. Then for every $s$ the map
  $S(\ell(s),c,\kappa_s)$ sends sections of $I(\chi,s)$ to sections of
  $I(\chi^{-1},-s)$. The third clause of `FamilyStatement` puts $f$ into a
  holomorphic family $F_z$ with $F_s=f$. Both sides of the covariance
  identity for $z\mapsto S(\ell(z),c,\kappa_z)F_z$ are entire
  (`subtraction_analytic`, `absPower_analytic`) and agree on $\Re z>0$ by
  `subtraction_eq` and `intertwine_covariant`. Mathlib's identity theorem
  `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` gives the identity at
  $z=s$. The right stabilizer of $f$ stabilizes the output by
  `subtraction_translate`.
- `realizes_of`: a map on functions that sends sections to sections, is
  additive and homogeneous on sections and commutes with right translation
  defines a morphism of representations $I(\chi,s)\to I(\chi^{-1},-s)$
  (`RealizesIntertwiner`). `subtraction_realizes` applies it to the
  subtraction.

## The p-adic data

`continuation_of_family` takes $\varphi_0=1_{\mathcal O}$, the indicator of
the lattice $\mathcal O$ = `T.additiveLattice 0`
(`Hecke.TestFunction.characteristic`), and $\kappa_s(g)=f_{\varphi_0}(g\,u(0))$,
which is `infinitySection` by definition. It is a holomorphic family by the
second and fourth clauses of `FamilyStatement`, and
$\kappa_s(1)=\varphi_0(0)=1$ by `test_chart`. Put

$$
\ell(s)=L(s,\chi)^{-1},\qquad A=\int_{\mathcal O^\times}\chi(x)\,dx,\qquad
c=\chi(-1)A .
$$

By `lFactor` and `lFactorAt`, $\ell(s)=1-\chi(\varpi)q^{-s}$ when the
conductor exponent of $\chi$ is zero and $\ell(s)=1$ otherwise, with
$q^{-s}$ = `spectralVariable T s`; in both cases $\ell$ is entire.

Let $\Re s>0$. Since $\chi$ is unitary, $|\chi(\varpi)|q^{-\Re s}<1$
(`ConvergesAt`), so $1-\chi(\varpi)q^{-s}\neq0$ by
`convergesAt_iff_norm_lt_one` and $L(s,\chi)\neq0$. The substitution
`changeOfVariables` at $b=0$ gives the integrability of
$x\mapsto\kappa_s(u(x))$ and

$$
\int_F\kappa_s(u(x))\,dx=\chi(-1)\,Z(s,\chi,1_{\mathcal O})
=\chi(-1)\,(1-\chi(\varpi)q^{-s})^{-1}A
$$

by `zeta_additiveLattice` at lattice level $0$. For conductor exponent zero
this gives $\ell(s)\int_F\kappa_s(u(x))\,dx=c$. For ramified $\chi$,
`setIntegral_integralUnits_characterExtension` gives $A=0$ and both sides
vanish. Reassociating the last product shows that `regularizedJ` at $s$ is
$S(\ell(s),c,\kappa_s)$.

The four clauses of `ContinuationStatement` follow.

1. The difference is Schwartz–Bruhat by `difference_mem`. For $\Re s>0$,
   $L(s,\chi)\neq0$, the integrals converge by `integrable_chart`, and
   `continuedJ` $=L\cdot S=L\,\ell\,J=J$ by `subtraction_eq`.
2. `regularizedJ` realizes a morphism for every $s$ by
   `subtraction_realizes`.
3. For $\Re s>0$, if the morphism $B$ realizes `regularizedJ`, then
   $L(s,\chi)\,B$ (Mathlib's scalar multiple of an `IntertwiningMap`)
   realizes `continuedJ`, which is $J$ by clause 1.
4. For a holomorphic family $f$, the outputs at $-z$ are sections of
   $I(\chi^{-1},z)$ by `subtraction_isSection` at $-z$; they are entire in
   $z$ by `subtraction_analytic` composed with negation; the common right
   stabilizer of $f$ stabilizes them by `subtraction_translate`. Finally
   `continuedJ` at $f_s$ and $g$ is $\ell(s)^{-1}$ times an entire function.
   The entire $\ell$ is meromorphic, so its inverse and the product are
   meromorphic (`AnalyticOnNhd.meromorphicOn`, `MeromorphicOn.inv`,
   `MeromorphicOn.mul`).

## Source and scope

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.7,
pp. 58–59, continue the intertwining integral meromorphically. The proof here
follows the subtraction formula of the statement instead: the integral is
regularized by subtracting a multiple of one fixed test, holomorphy comes from
the finite chart expansions of `FamilyStatement`, and intertwining for all
$s$ comes from the half-plane $\Re s>0$ by the identity theorem.
