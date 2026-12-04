# A residue limit for integrals with a power-scaling tail

This module contains the local-field analysis behind the residue expansion
in the proof of Lemma I.2.5 of Kazhdan and Patterson (*Metaplectic forms*,
Publ. Math. IHÉS 59 (1984), §I.2, pp. 64–66, PDF pp. 31–33). On p. 65 the
source evaluates the rank-one intertwining integral at the point where its
regularizing factor vanishes by splitting the integral over
\(t\in F\) into a compact part and a tail \(|t|\) large, on which the integrand
is a power of \(|t|\) times a function with the scaling law
\(G(w^n t)=|w|^{-n}G(t)\), and summing a geometric series over the classes of
\(F^\times/F^{\times n}\). This module proves the corresponding statement as
a limit along a real ray, without infinite sums: for \(0<r<1\) the tail
satisfies \(T(r)=\mathrm{Sh}(r)+r^nT(r)\) with \(\mathrm{Sh}(r)\) the integral
over one shell, so \((1-r^n)T(r)=\mathrm{Sh}(r)\), and the shell integral is a
finite sum over representatives of \(F^\times/F^{\times n}\).

The module is independent of covering groups. It also computes the measure
of the \(n\)-th powers of integral units, which turns the limit into the
scalar of the lemma.

Notation. \(F\) is a nonarchimedean local field (`IsNonarchimedeanLocalField`)
with valuation \(v\) (`valuation F`), \(\varpi\) a uniformizing element
(`IsUniformizingElement (valuation F) ϖ`), `ord hϖ t` the integer with
\(v(t)=v(\varpi)^{\mathrm{ord}\,t}\)
(`Conductor.UnramifiedPrincipalSeries.ord`), \(|\cdot|\) the normalized
absolute value `LocalField.residueNormalizedAbsoluteValue F`, \(\mu_F\) an
additive Haar measure on \(F\) and \(\mathcal O\) the ring of integers
`FML.ringOfIntegers F`. Nothing uses the value \(|\varpi|=q^{-1}\): every
formula is written with \(|\varpi|\).

## Order

- `residueAbs_eq_zpow_ord`: \(|t|=|\varpi|^{\mathrm{ord}\,t}\) for
  \(t\in F^\times\). The quotient \(t\varpi^{-\mathrm{ord}\,t}\) has valuation
  \(1\), hence absolute value \(1\)
  (`LocalField.residueNormalizedAbsoluteValue_unit`).
- `valuation_le_zpow_iff`: \(v(t)\le v(\varpi)^k\iff k\le\mathrm{ord}\,t\),
  since \(v(\varpi)<1\).
- `exists_ord_mem_of_mem_nhds_zero`: every neighbourhood of \(0\) contains all
  units of order at least some \(N\) (the basis of neighbourhoods of zero
  `IsValuativeTopology.hasBasis_nhds_zero'`).
- `ord_pow_nat`, `ord_inv`, `residueAbs_eq_one_of_ord_eq_zero`,
  `residueAbs_uniformizer_pos`: elementary consequences.

## Balls, shells and power classes

- `uniformizerBall ϖ k` is \(\varpi^k\mathcal O=\{t: v(t)\le v(\varpi)^k\}\).
  It is compact (`isCompact_uniformizerBall`, from
  `IsNonarchimedeanLocalField.isCompact_closedBall`) and measurable; it
  decreases in \(k\) (`uniformizerBall_anti`); `uniformizerBall_zero`
  identifies \(k=0\) with \(\mathcal O\); `units_mem_uniformizerBall_iff`
  says a unit lies in it iff \(k\le\mathrm{ord}\,t\); and
  `mul_mem_uniformizerBall_iff` says
  \(\varpi^m t\in\varpi^k\mathcal O\iff t\in\varpi^{k-m}\mathcal O\).
- `powerClassSet n ξ` is the coset \(\xi F^{\times n}\) as a subset of \(F\).
  It is open when \(n\ne 0\) in \(F\) (`isOpen_powerClassSet`): the
  subgroup of \(n\)-th powers is open in \(F^\times\)
  (`GaloisCohomology.Local.isOpen_range_powMonoidHom`) and \(F^\times\) is
  open in \(F\) (`IsOpenUnits`).
- `residueShell ϖ n a` is
  \(\varpi^a\mathcal O\setminus\varpi^{a+n}\mathcal O\); its elements are the
  units of order in \([a,a+n)\) (`units_mem_residueShell_iff`).
- `unitPowerSet F n` is \(\mathcal O^{\times n}\), the units of valuation
  \(1\) in the class of \(1\); `mem_unitPowerSet_iff` says these are exactly
  the \(n\)-th powers of units of order \(0\).
- `shellRep hϖ n a ξ` is the representative
  \(t_\xi=(\varpi^{j})^n\xi\) of the class of \(\xi\) with
  \(j=-\lfloor(\mathrm{ord}\,\xi-a)/n\rfloor\) (`shellExponent`), whose order
  \(a+((\mathrm{ord}\,\xi-a)\bmod n)\) lies in \([a,a+n)\)
  (`ord_shellRep`, `ord_shellRep_mem`).
- `residueShell_inter_powerClassSet`: the part of the shell in the class of
  \(\xi\) is the translate \(t_\xi\,\mathcal O^{\times n}\). An element
  \(\xi w^n\) of the shell has the same order as \(t_\xi\) modulo \(n\) and
  lies in the same window \([a,a+n)\), so \(t_\xi^{-1}\xi w^n\) is the
  \(n\)-th power of a unit of order \(0\).

## Scaling

- `integral_comp_mul_left_residueAbs`:
  \(\int\varphi(ct)\,d\mu_F(t)=|c|^{-1}\int\varphi\,d\mu_F\) for
  \(c\ne0\), by `integral_mul_left_scaling` with the inverse written in `ℂ`.
  `integrable_comp_mul_left_residueAbs`
  and `measure_preimage_mul_left_residueAbs` are the companion statements
  for integrability and for measures of preimages.

## The shell integral

`integral_residueShell`: let \(R\) be a finite set of representatives of
\(F^\times/F^{\times n}\) (each class contains exactly one element of
\(R\)), let \(G:F^\times\to\mathbb C\) satisfy
\(G(w^nt)=|w|^{-n}G(t)\), and let \(\varphi\) agree on units of order
\(k\in[a,a+n)\) with \(c(k)\,G(t)\). Then \(\varphi\) is integrable on the
shell and
\[
\int_{\varpi^a\mathcal O\setminus\varpi^{a+n}\mathcal O}\varphi\,d\mu_F
=\mu_F(\mathcal O^{\times n})\sum_{\xi\in R}
c\bigl(a+((\mathrm{ord}\,\xi-a)\bmod n)\bigr)\,|\xi|\,G(\xi).
\]
Proof: the shell is the disjoint union over \(\xi\in R\) of the pieces
\(t_\xi\mathcal O^{\times n}\). On a piece, \(\varphi\) is the constant
\(c(\mathrm{ord}\,t_\xi)G(t_\xi)\) (the scaling law with \(|w|=1\)), and the
piece has measure \(|t_\xi|\,\mu_F(\mathcal O^{\times n})\) by the scaling
of Haar measure. Finally \(|t_\xi|G(t_\xi)=|\xi|G(\xi)\)
(`residueAbs_shellRep_mul`), because \(t_\xi=(\varpi^j)^n\xi\).

## The residue limit

`tendsto_residue_integral`: let \(h_1:F\to\mathbb C\) be continuous,
\(e:F\to\mathbb Z\), \(G\) as above, and \(N,e_0\in\mathbb Z\) such that for
units of order at most \(-N\) one has \(e(t)=e_0-\mathrm{ord}\,t\) and
\(h_1(t)=G(t)\). If \(t\mapsto r^{e(t)}h_1(t)\) is integrable for every
\(\tfrac12\le r<1\), then
\[
(1-r^n)\int_F r^{e(t)}h_1(t)\,d\mu_F(t)\longrightarrow
\mu_F(\mathcal O^{\times n})\sum_{\xi\in R}|\xi|\,G(\xi)
\qquad(r\to1^-).
\]
Proof, with \(a=1-N-n\) and \(A=\varpi^{a+n}\mathcal O\):

1. The integral splits over \(A\), the shell
   \(\varpi^a\mathcal O\setminus A\) and the complement of
   \(\varpi^a\mathcal O\).
2. The substitution \(t\mapsto\varpi^{-n}t\) maps the complement of \(A\)
   onto the complement of \(\varpi^a\mathcal O\). For \(\mathrm{ord}\,t\le -N\)
   the integrand \(h_r(t)=r^{e(t)}h_1(t)\) satisfies
   \(h_r(\varpi^{-n}t)=r^n|\varpi|^{n}h_r(t)\), so with the Jacobian
   \(|\varpi|^{-n}\) the integral over the complement of
   \(\varpi^a\mathcal O\) is \(r^n\) times the integral over the complement
   of \(A\). Hence
   \((1-r^n)\int_F h_r=(1-r^n)\int_A h_r+\int_{\text{shell}}h_r\).
3. The shell integral is the finite sum of `integral_residueShell` with
   \(c(k)=r^{e_0-k}\); each term tends to its value at \(r=1\).
4. For \(r\in(\tfrac12,1)\), \(r^{k}\le(\tfrac12)^{k}+1\)
   (`zpow_le_half_zpow_add_one`), so \(|h_r|\le|h_{1/2}|+|h_1|\), which is
   integrable on the compact set \(A\) (\(h_1\) is continuous). The integral
   over \(A\) stays bounded while \(1-r^n\to0\).

## The mass of \(\mathcal O^{\times n}\)

`measureReal_unitPowerSet`: if \(n\ne0\) in \(F\) and \(F\) contains \(n\)
distinct \(n\)-th roots of unity (`Nat.card (rootsOfUnity n F) = n`), then
\[
\mu_F(\mathcal O^{\times n})=\frac{(1-|\varpi|)\,\mu_F(\mathcal O)\,|n|}{n}.
\]
Proof: the integral of \(|t|^{-1}\) over the shell
\(\mathcal O\setminus\varpi^n\mathcal O\) is computed in two ways.

- Annulus by annulus (`integral_inv_residueAbs_sphere`,
  `integral_inv_residueAbs_residueShell`): on
  \(\varpi^c\mathcal O\setminus\varpi^{c+1}\mathcal O\) the integrand is
  \(|\varpi|^{-c}\) and the measure is
  \(|\varpi|^c(1-|\varpi|)\mu_F(\mathcal O)\)
  (`measureReal_uniformizerBall`), so the shell gives
  \(n(1-|\varpi|)\mu_F(\mathcal O)\).
- By `integral_residueShell` with \(G(t)=|t|^{-1}\) and \(c=1\): the shell
  gives \(\mu_F(\mathcal O^{\times n})\cdot\#R\)
  (`measureReal_unitPowerSet_mul_card`).

The number of classes is the index of \(F^{\times n}\)
(`card_eq_index_of_representatives`), which is
\(n\cdot\#\mu_n(F)/|n|\) by Kazhdan–Patterson Lemma 0.3.2
(`kpLocalUnitPowerIndex`, proved in the module
`Langlands.Covering.KazhdanPatterson.KPLocalUnitPowerIndexProof`). With
\(\#\mu_n(F)=n\) this gives the formula.
