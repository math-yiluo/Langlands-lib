# The torus factor of the composite of the two operators of a simple reflection

Let \(\widetilde G\) be the extension of \(\mathrm{GL}_{m+1}(F)\) by a
central cocycle \(\sigma\) with values in \(\mu_n(F)\), where \((n:F)\neq0\).
Fix positions \(k\) and \(k'=k+1\). Let \(\tilde u(b)\) be
`kpTransvectionLift`, the canonical lift of \(1+bE_{kk'}\). Let \(g\) lie over
the permutation matrix of the transposition of \(k\) and \(k'\), and put
\(\bar{\tilde u}(b)=g^{-1}\tilde u(b)g\). For any such \(\sigma\) and every
\(t,s\in F\), this module writes \(\bar{\tilde u}(t)\,\tilde u(s)\) as a
lifted upper unipotent element, a middle factor \(\tilde t(t,s)\) and a lifted
lower unipotent element; this algebraic identity is a rearrangement of the
definition of \(\tilde t(t,s)\), with the field inverse of \(d=1+ts\). When
\(d\neq0\), the middle factor lies over
\(\operatorname{diag}(h_{kk'}(d^{-1}))\) and so belongs to the covered
diagonal torus; this is the Bruhat form.

The two regularized operators of a simple reflection, and their multipliers,
are defined only when \(\sigma\) restricts on the diagonal torus to
`torusPairing H c` for a bimultiplicative \(H\) (hypothesis `hσ`; a central
cocycle need not satisfy it) and every element of \(\mu_n(F)\) has \(n\)-th
power \(1\) (hypothesis `hA`). Under these hypotheses, and for an additive
Haar measure on \(F\) (for a Borel measurable structure on \(F\)), the
scalar function of their composite (`compositeSimpleScalar` in
`Langlands.Covering.KazhdanPatterson.KPSimpleCompositeScalar`) integrates
\(S_f(\bar{\tilde u}(t)\,\tilde u(s)\,x)\) over \(t\) and \(s\). Under `hσ`
and `hA`, this module computes the two multipliers of the regularized
integrals and shows, for \(d\neq0\), that a middle factor commuting with the
covered diagonal torus forces \(H(d,\cdot)=1\). If in addition the canonical coroot lift has the cocycle
defect of the section (`KPCorootSectionDefect`), it identifies the middle
factor when \(d\) is an \(n\)-th power.

Kazhdan and Patterson compute the same composite through the rank-one
Bruhat decomposition (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
pp. 68–71). The statements below are the cover-level identities behind that
computation.

## Single-entry pairings

- `kpRootDiagonal_prod_eq_one`: the entries of a root diagonal tuple
  \(h_{ij}(x)\) (\(x\) at \(i\), \(x^{-1}\) at \(j\)) multiply to \(1\).
- `torusPairing_kpRootDiagonal_mulSingle`,
  `torusPairing_mulSingle_kpRootDiagonal`: for \(i<j\), the torus pairing of
  \(h_{ij}(x)\) with the tuple having \(b\) at \(j\) and \(1\) elsewhere is
  \(H(x,b)\). In the other order it is \(1\). Only the pair \((i,j)\)
  contributes, and the determinant term vanishes by the previous item.

## The middle factor

For all \(t,s\in F\) and \(d=1+ts\), `kpSimpleCompositeTorus hn hk g t s` is
\[
\tilde t(t,s)=\tilde u(-s/d)\,\bar{\tilde u}(t)\,\tilde u(s)\,
  \bar{\tilde u}(-t/d),
\]
where \(x/d=x\,d^{-1}\) with the field inverse, so \(x/0=0\). Membership in
the covered torus is proved below only when \(d\neq0\).

- `kpTransvectionLift_eq_kpCanonicalRootLift`: \(\tilde u\) is the canonical root lift
  `kpCanonicalRootLift` of `Langlands.Covering.KazhdanPatterson.KPRankOneBruhat`, by
  uniqueness of homomorphic lifts of the root subgroup.
- `kpSimpleComposite_bruhat`: for every \(t,s\in F\),
  \(\bar{\tilde u}(t)\,\tilde u(s)=\tilde u(s/d)\,\tilde t(t,s)\,
  \bar{\tilde u}(t/d)\). The identity is a rearrangement of the definition
  using \(\tilde u(-b)=\tilde u(b)^{-1}\); it gives no information on
  \(\tilde t(t,s)\) by itself.
- `kpSimpleCompositeTorus_zero_left`: \(\tilde t(0,s)=1\).
- `inv_mul_kpTransvectionLift_mul_eq_kpCanonicalRootLift`: \(\bar{\tilde u}(c)\) is the
  canonical root lift for the opposite root \((k',k)\).
- `kpSimpleCompositeTorus_eq_kpCorootLift`: for \(t\neq0\) and \(d\neq0\),
  \(\tilde t(t,s)=\tilde h(-t^{-1})\,\tilde h(-d/t)^{-1}\). Here \(\tilde h\)
  is the canonical coroot lift `kpCorootLift`. This is
  `kpCanonicalRootLift_bruhat` of `KPRankOneBruhat`.
- `projection_kpSimpleCompositeTorus`, `kpSimpleCompositeTorus_mem`: when
  \(d\neq0\) (the first takes a unit \(d\) with \(d=1+ts\), the second a
  proof of \(1+ts\neq0\)), \(\tilde t(t,s)\) lies over
  \(\operatorname{diag}(h_{kk'}(d^{-1}))\), so it lies in the covered diagonal
  torus. `mem_leviPreimage_of_projection_eq` says that any lift of a diagonal
  matrix lies there. Nothing is claimed about the middle factor when
  \(d=0\).
- `inv_mul_lowerLift_mul`, `inv_mul_kpSimpleCompositeTorus_mul`: if \(a\)
  lies over \(\operatorname{diag}(\tau)\), then
  \(a^{-1}\bar{\tilde u}(x)a=\bar{\tilde u}(\tau_{k'}^{-1}\tau_k x)\) and
  \(a^{-1}\tilde t(t,s)a=\tilde t(\tau_{k'}^{-1}\tau_k t,\,
  \tau_k^{-1}\tau_{k'}s)\). The product \(ts\), and with it \(d\), is
  unchanged.

## Centrality and the value on \(n\)-th powers

Assume that \(\sigma\) restricts on the diagonal torus to the
parameter-\(c\) torus pairing `torusPairing H c` of a bimultiplicative \(H\)
(hypothesis `hσ`), and that \(\mu_n(F)\) is killed by \(n\) (hypothesis
`hA`). These hypotheses are in force for the rest of this page.

- `symbol_eq_one_of_commute`: let \(x\) lie over
  \(\operatorname{diag}(h_{kk'}(y))\) and commute with the section over the
  diagonal matrix with \(b\) at \(k'\). Then \(H(y,b)=1\). The commutator of
  two lifts of commuting matrices is the quotient of the two cocycle values
  (`CentralTwoCocycle.commutator_of_commute`), and these values are the
  single-entry pairings above.
- `symbol_eq_one_of_kpSimpleCompositeTorus_mem_center`: let \(d=1+ts\) be
  a unit. If \(\tilde t(t,s)\) commutes with the covered diagonal torus, then
  \(H(d,b)=1\) for every \(b\).
- `kpSimpleCompositeTorus_eq_inv_sectionMap`: let the canonical coroot lift
  have the cocycle defect of the section (`KPCorootSectionDefect`). If
  \(d=y^n\), then \(\tilde t(t,s)\) is the inverse of the section over
  \(\operatorname{diag}(h_{kk'}(y))^n\). For \(t\neq0\) the coroot defect
  \(\tilde h(y^n)\tilde h(-1/t)=\sigma(\cdot,\cdot)\,\tilde h(-y^n/t)\) has
  trivial cocycle factor, since \(H(y^n,\cdot)=H(y,\cdot)^n=1\). The result
  then follows from the previous coroot formula and
  `kpCorootLift_pow_eq_sectionMap`.

## The half modulus on a root diagonal

- `kpTorusHalfModulus_kpRootDiagonal`: on any element of the covered torus
  over \(\operatorname{diag}(h_{kk'}(x))\), the half modulus
  `kpTorusHalfModulus` takes the value \(|x|\) (residue-normalized absolute
  value). Under the transposition, `kpTorusHalfModulus_eq_mul` gives
  \(\delta^{1/2}(l)=\delta^{1/2}(g^{-1}lg)\,|x|/|x^{-1}|\). Here \(g^{-1}lg\)
  lies over \(\operatorname{diag}(h_{kk'}(x^{-1}))\), the image of \(l^{-1}\),
  so \(\delta^{1/2}(l)^2=|x|^2\).

## The multipliers

Let \(P\) be a `KPPrincipalSeriesCharacter` with central character
\(\omega\). Write
\(\chi_\alpha=\) `kpRootPowerCharacter σ H c n hA hσ ω k k'`, so
\(\chi_\alpha(y)=\omega(s(\operatorname{diag}(h_{kk'}(y))^n))\).

- `kpSimpleCenter_eq_kpTorusPowerSection`: the central element
  \(z_y=g^{-1}t\,g\,t^{-1}\) of
  `Langlands.Covering.KazhdanPatterson.KPSimpleBruhatTorus` is the power
  section at \(h_{k'k}(y)\). Here \(t\) is the section over the diagonal
  matrix with \(y^n\) at \(k\). This is the Weyl transport of power sections,
  `kpTorusPowerSection_weyl`.
- `KPPrincipalSeriesCharacter.simpleMultiplier_eq`: the multiplier
  \(\kappa(y)=\delta^{1/2}(z_y)\,\omega(z_y)\) of the regularized operator
  of `Langlands.Covering.KazhdanPatterson.KPRegularizedIntertwiner` equals
  \(|y|^{-n}\chi_\alpha(y)^{-1}\).
- `KPPrincipalSeriesCharacter.weylTwist_simpleMultiplier_eq`: the
  multiplier of the operator for `P.weylTwist hg` and \(g^{-1}\) equals
  \(|y|^{-n}\chi_\alpha(y)\). The central character of the twist is
  `kpWeylTwist σ hg ω`. Its root character at \((k,k')\) is
  \(\chi_{k'k}=\chi_\alpha^{-1}\) (`kpRootPowerCharacter_weylTwist`,
  `kpRootPowerCharacter_swap`).
