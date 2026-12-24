# Proof of `ChiParameterStatement`

`ChiParameterProof.chiParameter` proves `ChiParameterStatement` of
`Langlands.Endoscopy.Cover.ChiParameter`. Take a finite Galois extension $K/F$, a cover datum
$D$ on a finite signed set $R$, a topological group $W$ with a continuous surjection
$q:W\to\operatorname{Gal}(K/F)$, and a family `art` satisfying `IsArtinFamily`. Then all five
components of `ParameterFormulas q art` hold. The sources are Kaletha, *On L-embeddings and
double covers of tori over local fields*, Lemma 3.4.4, Definition 3.4.5 and Lemmas 3.4.7–3.4.8,
and Langlands–Shelstad, *On the definition of transfer factors*, §§2.4–2.5.

The proof transports the cochains to the classical setting by
`Langlands.Endoscopy.Cover.ChiParameterTransport` and applies the classical results there.
Only the existence of Weil choices is proved directly on the cover datum. The finite Galois
group is discrete and finite by the instances for finite-dimensional extensions. So the
stabilizers `weilFix q a` and `weilPairFix q a` are open (`isOpen_weilFix`,
`isOpen_weilPairFix`) and of finite index.

## Existence of Weil choices

`nonempty_weilChoice` builds a `WeilChoice` from the following data.

- Representatives: `orbitReps` is the image of `Quotient.out` on the signed orbits
  `AdmissibleSet.Orbit`. Because $q$ is surjective, `orbit_iff` shows that the orbit relation of
  `WeilChoice` (through elements of $W$) is `AdmissibleSet.signedRel` (through Galois elements).
  `orbitReps_orbit` gives the field `orbit`.
- Transversals: `finiteIndex_weilPairFix` shows that $W_{\pm a}$ contains the kernel of $q$, so
  it has finite index. `exists_finset_transversal` takes a right complement from Mathlib's
  `Subgroup.exists_isComplement_right`. The complement is finite by
  `Subgroup.IsComplement.finite_right`, and `isComplement_iff_existsUnique_mul_inv_mem`
  gives the transversal property of `IsRightTransversalIn`.
- $v_0=1$, and $v_1$ is `flipElement`: an element interchanging $a$ and $-a$ if there is one,
  and $1$ otherwise. `act_inv_of_flip` shows that $v^{-1}$ also interchanges $a$ and $-a$.
  `pair_transversal_of_flip` and `pair_transversal_of_not_flip` check that $\{1,v_1\}$ is a
  right transversal of $W_a$ in $W_{\pm a}$ in the two cases. If $v$ interchanges $a$ and
  $-a$ (`pair_transversal_of_flip`, hypothesis `hv`), then $\sigma_{xv^{-1}}a=-\sigma_x a$ for
  every $x$, so for $x\in W_{\pm a}$ exactly one of $x$ and $xv^{-1}$ fixes $a$, since
  $-a\neq a$. If no element interchanges $a$ and $-a$ (the asymmetric case,
  `pair_transversal_of_not_flip`), then $W_{\pm a}=W_a$ and $v_1=v_0=1$, so the transversal is
  $\{1\}$.
- The gauge is positive exactly on the indices $\sigma_t^{-1}a$, for $a$ a representative and
  $t$ in its transversal. The gauge property is `RootChiParameter.choice_flip`
  (in `RootChiParameterProof`), and the field `positive` holds by definition.

## ζ-data

`product_mul` proves that the orbit product $B_\zeta$ is a 1-cocycle. By `product_eq` it is the
product over the representatives of `orbitCochain`. `ChiCochainCoboundary.cobdry_prod`
reduces the differential $B(v)\,{}^{v}B(w)\,B(vw)^{-1}$ of the product to those of the orbit
cochains. Each orbit cochain is a 1-cocycle by the Library's
`TransferFactor.orbitCochain_isDualCocycle` (module `TransferFactor.ChiDataCochain`, LS (2.5)
and (2.6.3)), applied to the conditions `isChiQuotientAt` of `ChiParameterTransport` and to
the transversals of `isChiChoice`, so its differential is trivial.

`continuous_product` proves continuity. Each coordinate of $B_\zeta$ is a finite product of
integer powers of $w\mapsto\zeta_a(\operatorname{art}(v_0(u_t(w))))$. The maps `cosetCocycle`
are continuous because the representative of an open subgroup's right coset is locally
constant (`cosetRep_eq_of_mem`, `isLocallyConstant_cosetRep`, `continuous_cosetCocycle`). The
reciprocity map is continuous on $W_a$ and the character is continuous on $F_a^\times$.
`continuous_analyticDual` reduces continuity into the analytic dual to the coordinates.
`zetaCocycle` packages $B_\zeta$ as an element of `ordinaryCocycles`.

## Parameter lifts

`chiParameter_mul` is the differential of the χ-data cochain $r_{p,\chi}$ in any gauge $p$
(Kaletha, proof of Lemma 3.4.7, item (3), which uses LS Lemma 2.5.A):
$$
r_{p,\chi}(vw)=r_{p,\chi}(v)\cdot{}^{v}r_{p,\chi}(w)\cdot t_p(q v,q w).
$$
`chiParameter_eq` rewrites both sides as values of `chiCochain`. The classical
`ChiCochainCoboundary.chiCochainCoboundary` gives $r(v)\,{}^{v}r(w)\,r(vw)^{-1}$ as
`gaugeTwoCocycle`. `titsValue_eq` identifies this with the Tits cocycle of `P.cocycle p`
through `TitsSystem.eval`. Since the sign cocycle is its own inverse (`gaugeTwoCocycle_inv`),
`eq_mul_of_cobdry` solves for $r(vw)$. `continuous_chiParameter` adds the locally constant
factor $s_{p/p_A}(q w)$ to `continuous_product`. `parameterLift` packages
$w\mapsto(r_{p,\chi}(w),q(w))$ as a continuous homomorphism into the twisted product of
`TorusLGroup (P.cocycle p)`. `parameterLift_left` records its first coordinate.

## Change of choices and of gauge

`chiParameter_change` proves the fourth component. For Weil choices $A$, $B$ and gauges $p$,
$r$ there is $a$ with
$$
r^{B}_{r,\chi}(w)=a\cdot r^{A}_{p,\chi}(w)\,s_{p/r}(q w)\cdot{}^{w}a^{-1}.
$$
The proof has two steps.

1. Same gauge $r$. `ChiChoiceChange.chiCochain_change` replaces the representatives and
   transversals of $A$ by those of $B$ (with conjugated $v_0,v_1$).
   `ChiChoiceChange.chiCochain_vchange` then replaces $v_0,v_1$ by those of $B$.
   `ChiChoiceChange.IsCohom.trans` composes the two coboundaries. Their inputs are the
   transported data, with the gauge `gaugePred D r` and $-\alpha\ne\alpha$ on `auxRoots`. This
   gives $h$ with $r^{B}_{r}(w)=h\,r^{A}_{r}(w)\,({}^{w}h)^{-1}$.
2. Change of gauge. By definition $r^{A}_{r}=s_{r/p_A}\,B_\chi$ and $r^{A}_{p}=s_{p/p_A}\,B_\chi$.
   `CoverDatum.gaugeChange_mul` (in `SignedGaugeProducts`) gives $b$ with
   $s_{p/r}\,s_{r/p_A}=b\,s_{p/p_A}\,{}^{s}b^{-1}$. The values of $s_{p/r}$ are their own
   inverses (`gaugeChange_eq`, `signProduct_inv`). The identity in a commutative group with a
   distributive action, `cobdry_change`, then gives the claim with $a=hb$.

## Change of χ-data

`product_mul_data` shows that the orbit product is multiplicative in the character data,
factor by factor (`tensorPoint_mul_left`). `chiParameter_mul_data` gives
$r_{p,\chi\zeta}=r_{p,\chi}B_\zeta$, the fifth component.
