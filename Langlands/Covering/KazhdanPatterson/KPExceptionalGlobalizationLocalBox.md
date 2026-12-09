# Bruhat sections over boxes of the local diagonal torus

Let \(K\) be a number field containing a primitive \(n\)-th root of
unity, \(v\) a place of \(K\) and \(F=K_v\). The local factor at \(v\)
of the Kazhdan–Patterson adelic cover of \(\mathrm{GL}_r\)
(`kpNumberFieldAdelicCocycleData`) is built as follows. The Steinberg
extension of \(\mathrm{SL}_{r+1}(F)\) (`typeASteinbergProjection`) is
pushed out along a supplied homomorphism \(\rho_v\) from the kernel of
the Steinberg projection to \(\mu_n\); the pushout is pulled back to
\(\mathrm{GL}_r(F)\) along the bottom-right determinant embedding
\(g\mapsto\operatorname{diag}(g,\det g^{-1})\) into
\(\mathrm{SL}_{r+1}(F)\) (`determinantEmbedding`), twisted by the
determinant and normalized at the level.
`kpNumberFieldLocalBruhatEquiv` identifies it, over the identity of
\(\mathrm{GL}_r(F)\) and of \(\mu_n\), with the extension \(E_Q\) of the
normalized Bruhat cocycle \(Q_v\) (`kpNumberFieldLocalBruhatCocycle`).

Let \(H_v(a,b)\) be the Steinberg symbol `placeSteinbergSymbol` at \(v\)
evaluated at \((b,a)\) (`kpNumberFieldPlacePairing`,
`kpNumberFieldPlacePairing_apply`). From the subgroup definitions on,
the module assumes that the kernel maps match these symbols: for every
place \(v\), every root \(\alpha\) of \(\mathrm{SL}_{r+1}\)
(`TypeARoot (r + 1)`) and all \(a,b\in F^\times\),
\[
\rho_v\bigl(D_\alpha(a,b)\bigr)=H_v(a,b)^{-1},
\]
where \(D_\alpha(a,b)\) is the Steinberg coroot defect
`typeASteinbergDefect α a b` (hypothesis `hcoeff`). Under this
hypothesis, on the diagonal torus,
\(Q_v(\operatorname{diag}t,\operatorname{diag}u)\) is the torus pairing
\(\langle t,u\rangle_c\) (`torusPairing`) of \(H_v\)
(`kpNumberFieldLocalBruhatCocycle_diagonal`, which uses `hcoeff` at the
simple roots). For other kernel maps the cocycle on the torus is in
general different, so every result below that involves the box section
depends on `hcoeff`. This module uses that description to produce
subgroups of the local cover lying over boxes of diagonal tuples. Such
local subgroups can be glued, place by place, into a subgroup of the
covered adelic diagonal torus; this module itself only constructs the
local subgroups.

## Valuation rings

- `valuationSubring_mem_of_pow_mem`: if \(a\in L^\times\) and
  \(a^m\in A\) for a valuation subring \(A\) of a field \(L\) and
  \(m\ne 0\), then \(a\in A\). If \(a\notin A\) then \(a^{-1}\in A\),
  and \(a=a^m\cdot(a^{-1})^{m-1}\in A\).
- `mem_units_kpNumberFieldIntegralRings_of_pow_mem`: at a place prime to
  \(n\) (`kpNumberFieldTamePlaces`, which contains only finite places),
  for \(m\ne 0\), a unit of \(F\) whose \(m\)-th power is an integral
  unit is an integral unit (apply the previous statement to \(a\) and
  \(a^{-1}\)).
- `diagonalUnits_mem_integralSubgroup`: a diagonal matrix whose entries
  are integral units lies in \(\mathrm{GL}_r(\mathcal O_v)\)
  (`GeneralLinearGroup.integralSubgroup`).

## Boxes on which the torus pairing vanishes

`IsKPPlacePairingTrivial hζ c v B` says that
\(\langle\tau,\tau'\rangle_c=1\) for all \(\tau,\tau'\) in a subgroup
\(B\) of \((F^\times)^r\). Two families of such subgroups are used:

- `isKPPlacePairingTrivial_range_pow`: the subgroup of \(n\)-th powers,
  because the pairing takes values in \(\mu_n\) and is bimultiplicative
  (`torusPairing_kpNumberFieldPlacePairing_pow_left`);
- `torusPairing_kpNumberFieldPlacePairing_units`: at a place prime to
  \(n\), the pairing vanishes on tuples of integral units, since the tame
  Hilbert symbol is trivial on pairs of units
  (`finitePlaceSteinbergSymbol_units`).

## The box section and the box subgroup

For such a box \(B\), assuming `hcoeff`, `kpLocalBoxSection` is the
homomorphism
\(B\to E_Q\), \(\tau\mapsto s_Q(\operatorname{diag}\tau)\), where
\(s_Q\) is the set-theoretic section with trivial coefficient
(`NormalizedTwoCocycle.Extension.sectionMap`). It is multiplicative
because
\(s_Q(g)s_Q(h)=\iota(Q_v(g,h))\,s_Q(gh)\) and
\(Q_v(\operatorname{diag}\tau,\operatorname{diag}\tau')
=\langle\tau,\tau'\rangle_c=1\), the middle equality being the
diagonal formula under `hcoeff`.

`kpLocalBoxSubgroup` is the preimage under
`kpNumberFieldLocalBruhatEquiv` of its range. By
`mem_kpLocalBoxSubgroup_iff`, an element \(x\) of the local cover lies in
it exactly when its image in \(E_Q\) has trivial coefficient and \(x\)
lies over \(\operatorname{diag}\tau\) for some \(\tau\in B\). Consequences:

- `eq_one_of_mem_kpLocalBoxSubgroup`: an element of a box subgroup lying
  over the identity matrix is trivial (the box subgroup meets the image
  of \(\mu_n\) trivially);
- `mem_kpLocalBoxSubgroup_of_mem`: an element of one box subgroup lying
  over a tuple of a second box lies in the second box subgroup (the
  condition on the coefficient does not depend on the box).

## Powers

`pow_mem_kpLocalBoxSubgroup` is the power principle. If \(x\) lies over
\(\operatorname{diag}\theta\), then by `kpDiagonalCover_pow` the image of
\(x^n\) in \(E_Q\) is
\[
\iota\bigl(a^n\langle\theta,\theta\rangle_c^{\binom n2}\bigr)\,
s_Q(\operatorname{diag}\theta^n),
\]
where \(a\in\mu_n\) is the coefficient of the image of \(x\) in
\(E_Q\) and \(\iota(a)\) its inclusion in \(E_Q\). Since
\(\mu_n\) is killed by \(n\), if
\(\langle\theta,\theta\rangle_c^{\binom n2}=1\) and \(\theta^n\in B\)
then \(x^n\) lies in the box subgroup of \(B\); no condition on \(x\)
beyond lying over \(\operatorname{diag}\theta\) is needed.

`kpLocalCorootLift_pow_mem_kpLocalBoxSubgroup`: the canonical coroot word
`kpLocalCorootLift` at \(a^n\) for a root \((i,j)\), \(i\ne j\), lies in
the box subgroup of \(n\)-th powers, because
`kpLevelNormalizedBruhatEquiv_powerCoroot` computes its image in \(E_Q\)
as \(s_Q\) of the diagonal matrix with \(a^n\) at \(i\), \(a^{-n}\) at
\(j\) and \(1\) elsewhere; this Library formula, too, is stated under
`hcoeff`.

`mem_liftedLevel_of_left_eq_one`: at a place prime to \(n\), let \(x\)
lie over \(\operatorname{diag}(\beta^n)\) with \(\beta\) a tuple of
integral units, and let the image of \(x\) in \(E_Q\) have trivial
coefficient. Then \(x\) lies in the lifted level `liftedLevel`, the image
of \(\mathrm{GL}_r(\mathcal O_v)\) under the level section. Indeed, let
\(y\) be the level lift of \(\operatorname{diag}\beta\). Both \(x\) and
\(y^n\) (by the power principle) lie in the box subgroup of integral unit
tuples, and they lie over the same matrix. So \(x=y^n\), which lies in the
lifted level.

## Origin

The box subgroups are an auxiliary construction, derived here and not
taken from the literature. They rest on the diagonal cocycle and the
determinant twist of the Kazhdan–Patterson cover (D. A. Kazhdan and
S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §0.1,
pp. 39 and 41), which the Library's formula
`kpNumberFieldLocalBruhatCocycle_diagonal` expresses under `hcoeff`, and
on the restricted-product construction of the adelic cover. They are
intended for globalizing exceptional central characters: glued over the
places, they give a subgroup of the covered adelic diagonal torus that
meets \(\mu_n\) trivially and is to be shown open relative to the
preimage of the power center. The full adelic cover is not the right
ambient space for openness: for \(r\ge 2\) the projection of such a
glued subgroup consists of diagonal matrices, which have empty interior
in \(\mathrm{GL}_r\) of the adeles. Neither the gluing nor the openness
is proved in this module.
