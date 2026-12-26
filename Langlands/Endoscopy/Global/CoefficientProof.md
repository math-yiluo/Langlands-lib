# Independence of $\iota(G,G')$ from the realized representative

`Langlands.Endoscopy.Global.Setting.coefficientIndependence` proves
[`Setting.CoefficientIndependenceStatement`](Coefficient.md): for every class
$c\in\mathcal E_{\rm ell}(G)$ and any two realized representatives `x y :
S.RealizedRepresentative c`, `x.coefficient = y.coefficient`. The two representatives may
have different data, different global cocycles and different realizing groups $G'$.

The coefficient of a realized representative is `arthurCoefficient` (Arthur, *The
Endoscopic Classification of Representations*, (3.2.4)) of the global data
`Realization.globalData` built in [`Coefficient`](Coefficient.md):
\[
 \iota=|\pi_0(\kappa_G)|^{-1}\cdot k\cdot b^{-1}\cdot|\mathrm{Out}(G')|^{-1},\qquad
 k=\frac{|\ker^1(F,Z(\widehat{G'}))|}{|\ker^1(F,Z(\widehat G))|},
\]
with $b$ the barred centre order `barredCentreOrder`
$=[Z(\widehat{G'})^\Gamma:Z(\widehat{G'})^\Gamma\cap Z(\widehat G)^\Gamma]$ and
$\kappa_G$ = `kappaG`. Since both representatives lie in the class $c$, `Quotient.exact`
gives an element $g\in\widehat G$ with `x.datum.IsEquivalence y.datum g`: conjugation by
$(g,1)$ carries the group $\mathcal G'_x$ onto $\mathcal G'_y$ and $g s_x g^{-1}\in
Z(\widehat G)s_y$. The proof shows that each factor is unchanged.

* $|\pi_0(\kappa_G)|$ involves only the ambient L-group `S.L.untwisted`, the same for
  both representatives.
* $b$ and $|\mathrm{Out}(G')|$ agree by `barredCentreOrder_eq` and `card_out_eq`.
* $k$ agrees by `k_eq`.

## Conjugation of subgroups

`map_conj_eq` shows that the image of a subgroup $P$ under `MulAut.conj g` is $Q$ when
$gPg^{-1}\subseteq Q$ and $g^{-1}Qg\subseteq P$. With Mathlib's
`Subgroup.relIndex_map_map_of_injective` this gives `relIndex_eq_of_conj`: such a $g$
preserves relative indices.

For an equivalence $g$ from a datum $D$ to a datum $E$ (and its inverse
`IsEquivalence.symm`, an equivalence from $E$ to $D$), the following lemmas use
`Setting.mem_group_of_isEquivalence` and `Setting.conj_mem_dual_of_isEquivalence` from
[`EllipticData`](EllipticData.md):

* `conj_fixedG`: an element of $\widehat G$ commutes with every element of `fixedG L`,
  which centralizes the whole L-group; so conjugation by $g$ fixes `fixedG L` pointwise.
* `conj_mem_centreH`: $g\,Z(\widehat{G'_D})\,g^{-1}\subseteq Z(\widehat{G'_E})$ (`centreH`).
* `conj_mem_fixedH`: the same for the fixed centres `fixedH`, elements of $\widehat{G'}$
  whose image in the L-group centralizes $\mathcal G'$.
* `conj_mem_aut`: $g\,\mathrm{Aut}(D)\,g^{-1}\subseteq\mathrm{Aut}(E)$, by composing the
  equivalences $g^{-1}$, an automorphism of $D$, and $g$ (`IsEquivalence.trans`).
* `conj_mem_outKernel`: the same for `outKernel`, the automorphisms acting on
  $\widehat{G'}$ by an inner automorphism; the inner element $h$ is replaced by $ghg^{-1}$.

`barredCentreOrder` is `(fixedG L).relIndex (fixedH D)` and `Nat.card D.Out` is
`D.outKernel.relIndex D.aut` by definition, so `relIndex_eq_of_conj` gives
`barredCentreOrder_eq` and `card_out_eq`.

## The ratio $k$

The ambient centre model `(globalData ...).G` has the character module
$\pi_1(G^*)$ with its Galois action for both representatives, so its kernel order is the
same by definition. For the endoscopic centre models `(globalData ...).H`, whose character
modules $\pi_1(G'_x)$ and $\pi_1(G'_y)$ come from different groups, the file proves the
general `kernelOrder_eq` for two `CentreModel`s $C_1,C_2$ over a dense projection
$p:W\to\Gamma_F$ and an element $g$ such that conjugation by $g$ exchanges their central
subgroups $Z_1,Z_2$, every $w\in W$ lifts to the first group of lifts $B_1$, and
$(g b_1 g^{-1}, w)\in B_2$ for $(b_1,w)\in B_1$.

* `coord` turns the evaluation coordinates `C.eval : Z ≃* (Multiplicative M →* ℂˣ)` into an
  additive equivalence of $Z$ with $\mathrm{Hom}_{\mathbb Z}(M,\mathbb C^\times)$, the
  carrier of `centreRep C.ρ`, whose Galois action is `charRep C.ρ`.
* `coord_action` restates the field `CentreModel.action`: conjugation by a lift
  $b\in B$ is, in these coordinates, the action of $p(b_2)$.
* `conjEquiv` is conjugation by $g$ as an isomorphism $Z_1\cong Z_2$, and `charEquiv` is
  the induced linear isomorphism of character modules,
  $\Psi=\mathrm{coord}_2\circ\mathrm{conj}_g\circ\mathrm{coord}_1^{-1}$.
* `charEquiv_comm` proves that $\Psi$ is Galois-equivariant. For $\sigma\in\Gamma_F$, the
  kernels of the two actions are open (`CentreModel.smooth`) and $p$ has dense image, so
  `exists_mem_ker_of_dense` gives $w\in W$ with $\sigma^{-1}p(w)$ in both kernels;
  `centreRep_eq_of_mem_ker` replaces $\sigma$ by $p(w)$ in both actions. Lifting $w$ to
  $b\in B_1$, `coord_action` for $b$ on $C_1$ and for $(gb_1g^{-1},w)\in B_2$ on $C_2$
  reduce equivariance to $g(b_1zb_1^{-1})g^{-1}=(gb_1g^{-1})(gzg^{-1})(gb_1g^{-1})^{-1}$.
* `Rep.mkIso` turns $\Psi$ into an isomorphism `centreRep C₁.ρ ≅ centreRep C₂.ρ`, and
  `card_absoluteSha_eq` shows that isomorphic smooth modules have localization kernels
  `absoluteSha` of the same order. That lemma maps classes by `coeffMap`, which preserves
  local triviality at every finite and real place (`coeffMap_mem_absoluteSha`, through
  `map_coeffMap` and `cohomologyMap_map`). Since `kernelOrder` is the order of
  `kerOne C.ρ C.smooth`, the localization kernel of `centreRep C.ρ` in degree 1, this
  proves `kernelOrder_eq`.

`k_eq` applies `kernelOrder_eq` to the endoscopic centre models of $x$ and $y$: the
projection is `S.projection` with dense image `S.dense`; the central subgroups are
`centreH` of the two data, exchanged by `conj_mem_centreH` for $g$ and $g^{-1}$; lifts
exist by the continuous section `EndoscopicDatum.split`; and
`Setting.mem_group_of_isEquivalence` gives $(gb_1g^{-1},w)\in\mathcal G'_y$.

## The final step

`Setting.coefficientIndependence` unfolds both coefficients to `arthurCoefficient` and
rewrites with `k_eq`, `barredCentreOrder_eq` and `card_out_eq`. The two sides then agree.
