# Unit orbital integrals on corresponding regular similitude classes in the field case

Notation as in `Langlands.BaseChange.Unitary.SimilitudeFieldDescent`: \(F\) a nonarchimedean local
field of characteristic zero, \(\breve F\) the fraction field of `Integers F`, \(D\) an
`UnramifiedSimilitudeDatum F n` with base similitudes \(G_F\) (`D.base.G`), extended similitudes
\(G_L\) (`D.upper.G`), base change \(b\) (`D.baseChange`), norm \(N\) (`D.norm`) and twisting
automorphism \(\theta\) (`D.action`), and \(P\) a `FieldCompletedCoordinates D` with completed
coordinates \(\Psi\) = `P.groupMap` into \(A=\bigl(\mathrm{GL}_n(\breve F)\times\breve
F^\times\bigr)^{k+1}\), Kottwitz level `P.level`, twist `P.twist`, and the homeomorphic group
isomorphisms `P.baseEquiv : D.base.G ≃ₜ* P.level.G` and `P.upperEquiv : D.upper.G ≃ₜ* P.level.GE`.

R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio Math. 60 (1986),
§1–§4, printed pp. 240–250 (`kottwitz-1986-base-change-unit-elements`), compares the orbital
integral of the unit of the hyperspecial Hecke algebra at \(\gamma\) with the twisted orbital
integral of the unit at \(\delta\), when \(\gamma\) and \(\delta\) correspond through a witness
\(c\), using the centralizer measures transported by the homeomorphism attached to \(c\). The
Library states this abstractly for a Kottwitz level as `kottwitzUnitOrbitalIntegral_eq`. This file
carries that comparison to the similitude groups \(G_F\) and \(G_L\) in the case where the
coefficients of \(D\) form a field. There the measures on the centralizers come from one Haar
measure on the centralizer of a regular semisimple \(\gamma\), through the conjugations attached
to the stable conjugacy of \(\gamma\) and \(x\) and to the norm relation between \(\gamma\) and
\(\delta\). It plays the role that `Langlands.BaseChange.Unitary.RegularUnitOrbitalComparison`
plays for unitary groups.

## Statements

- `conj_agree_of_commute_centralizer hpq hz hc`: in a group, if \(p a p^{-1}=q a q^{-1}\), \(z\)
  commutes with \(a\) and the centralizer of \(a\) is commutative, then
  \(p z p^{-1}=q z q^{-1}\).
- `KottwitzLevel.thetaHom L t`: the twisting automorphism `L.theta t` of a Kottwitz level, as a
  monoid endomorphism of the extended group; `KottwitzLevel.thetaHom_apply`. It is the twisting
  map used by `KottwitzLevel.centralizer`.
- `D.upper_multiplier_baseChange g`: the multiplier of \(b(g)\) is the image of the multiplier of
  \(g\) under \(F\to L\).

Completed coordinates:

- `P.linearMap`: the completed coordinates of an extended linear unit \(h\), with multiplier
  entries \(1\).
- `P.groupMap_eq_of_conj hm hν`: if the matrix of \(g'\) is the conjugate by \(h\) of the
  matrix of \(g\) and the multipliers agree, then \(\Psi(g')=\Psi_{\mathrm{lin}}(h)\,\Psi(g)\,
  \Psi_{\mathrm{lin}}(h)^{-1}\), with \(\Psi_{\mathrm{lin}}\) = `P.linearMap`.
- `P.exists_coord_factor r`: the completed coordinate \(\psi_r\) factors through one factor of the
  extended coefficients (assumes `IsDomain (Integers F)`).
- `P.commute_of_commute_groupMap hg hs ht`: for a regular semisimple extended similitude \(g\),
  any two elements of \(A\) commuting with \(\Psi(g)\) commute with each other.

With the topology on \(\breve F\) from `frobeniusCompletionTopology F` and its valuation, and with
\(\theta_G=\mathrm{id}\) on \(G_F\), \(\theta_H=\theta\) on \(G_L\) and
\(\theta_E\) = `KottwitzLevel.thetaHom P.level P.twist`:

- `P.upperEquiv_actionHom x`: `P.upperEquiv` intertwines \(\theta_H\) and \(\theta_E\)
  (`P.upperEquiv_action` with the twisting maps as monoid endomorphisms).
- `P.centralizer_transport hγ hx hνx hδ hνδ hc e he eid heid`: let \(\gamma\) be regular
  semisimple, let \(x\) be stably conjugate to \(\gamma\) by a linear unit `hG` (`hx`, `hνx`) and
  let \(\gamma\) be a norm of \(\delta\) by a linear unit `hH` (`hδ`, `hνδ`). Let \(c\) witness
  Kottwitz's relations for `P.baseEquiv x` and `P.upperEquiv δ`, and let \(e\) be a homeomorphic
  isomorphism of their centralizers acting by conjugation by \(c\) in \(A\) (`he`). Let `eid`
  identify the ordinary centralizer of \(x\) with its \(\theta_G\)-twisted centralizer by the
  identity on elements (`heid`). Then the transport of the centralizer of \(\gamma\) to that of
  \(x\) (`D.base.centralizerConj`, then `eid`), followed by the transport to the level
  (`twistedCentralizerEquiv` along `P.baseEquiv`) and by \(e\), equals the transport to the
  twisted centralizer of \(\delta\) (`D.twistedCentralizerConj`) followed by the transport to the
  level along `P.upperEquiv`.
- `P.compare_regularUnitOrbitalIntegrals hγ x δ hc μG μH hμG hμH oG oH m hx hνx hδ hνδ eid heid
  hmG hmH`: let `oG`, `oH` be regular orbital measure choices for the Haar measures \(\mu_G\),
  \(\mu_H\) on \(G_F\), \(G_L\), with \(\mu_G(K_F)=\mu_H(K_L)=1\) for the hyperspecial units
  \(K_F\) = `D.base.K.subgroup`, \(K_L\) = `D.upper.K.subgroup`. Suppose the centralizer
  measures of `oG` at \(x\) and of `oH` at \(\delta\) are the images of one measure \(m\) on the
  centralizer of \(\gamma\), under the two transports above (`hmG`, `hmH`), and that \(c\)
  witnesses Kottwitz's relations for `P.baseEquiv x` and `P.upperEquiv δ`. Then the orbit
  function of \(\mathbf 1_{K_F}\) at \(x\) is integrable for the quotient measure of `oG` if and
  only if the \(\theta\)-twisted orbit function of \(\mathbf 1_{K_L}\) at \(\delta\) is
  integrable for that of `oH`, and the two orbital integrals agree:
  \[
  \int_{G_x\backslash G_F}\mathbf 1_{K_F}(g^{-1}xg)\,dg
  =\int_{G_{\delta\theta}\backslash G_L}\mathbf 1_{K_L}(h^{-1}\delta\,\theta(h))\,dh .
  \]

## Proof

`conj_agree_of_commute_centralizer`: from \(p a p^{-1}=q a q^{-1}\) the element \(q^{-1}p\)
commutes with \(a\), hence with \(z\), and
\(p z p^{-1}=q\,(q^{-1}p)\,z\,p^{-1}=q\,z\,(q^{-1}p)\,p^{-1}=q z q^{-1}\).

`P.groupMap_eq_of_conj` is checked coordinatewise: the matrix entry of each coordinate is the image
under a ring homomorphism, so it respects the conjugation, and the multiplier entries are
unchanged. For `P.commute_of_commute_groupMap`, write \(\psi_r(y)=f(y_w)\) by
`P.exists_coord_factor`, which applies `exists_factor_of_single_ne_zero` to a factor whose
idempotent is not killed by \(\psi_r\) (one exists since the idempotents sum to \(1\)). The
\(r\)-th matrix entry \(X\) of \(\Psi(g)\) is the image under \(f\) of the \(w\)-component of the
matrix of \(g\), whose characteristic polynomial is separable by regularity; so \(X\) has separable
characteristic polynomial. An element commuting with \(X\) is then a polynomial in \(X\)
(`exists_eq_sum_pow_of_commute`), so two such elements commute. The multiplier entries commute
since \(\breve F^\times\) is commutative.

`P.centralizer_transport`: Kottwitz's first relation (`kottwitzFixedPointCorrespondence`) with
`P.upperEquiv_norm`, `P.upperEquiv_val` and `P.baseEquiv_val` gives
\(\Psi(N\delta)=c\,\Psi(b(x))\,c^{-1}\). By `P.groupMap_eq_of_conj`, with \(a=\Psi(b(\gamma))\),
\(L_G\) the completed coordinates of the base change of `hG` and \(L_H\) those of `hH`, we have
\(\Psi(b(x))=L_G a L_G^{-1}\) and \(\Psi(N\delta)=L_H a L_H^{-1}\), hence
\((cL_G)a(cL_G)^{-1}=L_H a L_H^{-1}\). For \(z\) in the centralizer of \(\gamma\), both sides of the
claimed identity, evaluated at \(z\) and mapped to \(A\), are \((cL_G)\Psi(b(z))(cL_G)^{-1}\) and
\(L_H\Psi(b(z))L_H^{-1}\) respectively, by `he`, `heid`, `D.base.centralizerConj_matrixUnit`,
`D.twistedCentralizerConj_matrixUnit` and `P.groupMap_eq_of_conj`. Since \(\Psi(b(z))\) commutes
with \(a\) and the centralizer of \(a\) in \(A\) is commutative (`P.commute_of_commute_groupMap`
for the regular semisimple \(b(\gamma)\), `D.regular_baseChange`),
`conj_agree_of_commute_centralizer` shows that they agree.

`P.compare_regularUnitOrbitalIntegrals`: the level `P.level` satisfies the hypotheses of
`kottwitzUnitOrbitalIntegral_eq`: \(\sigma\) is continuous, \(K_E\) is compact and open, and the
extended group is locally compact and second countable. Its last statement, applied to
`P.baseEquiv x`, `P.upperEquiv δ` and \(c\), gives a homeomorphic isomorphism \(e\) of the
centralizers acting by conjugation by \(c\), together with the matching statement for every
choice of Haar measures normalized on \(K\), \(K_E\) and compatible quotient measures. All data
are transported to the level along `P.baseEquiv` and `P.upperEquiv`:

- the Haar measures, which stay Haar measures with \(K\) and \(K_E\) of measure \(1\), by
  `P.baseEquiv_mem_level` and `P.upperEquiv_mem_level`;
- the centralizer measures, along `twistedCentralizerEquiv`;
- the quotient measures, along `twistedOrbitQuotientEquiv`.

Compatibility of the quotient measures is preserved (`isCompatible_map_equiv`). On the
\(\delta\) side the matching statement needs the centralizer measure \(e_*m_G'\). Writing the
centralizer measures through \(m\) (`hmG`, `hmH`) and composing pushforwards, `P.centralizer_transport`
shows that \(e_*m_G'\) is the transported centralizer measure of `oH` at \(\delta\). Finally
`integrable_and_twistedOrbitalIntegral_map_equiv` identifies integrability and the orbital
integrals on the level with those on \(G_F\) and \(G_L\) for the pulled-back functions. These are
the units \(\mathbf 1_{K_F}\) and \(\mathbf 1_{K_L}\), since \(\mathbf 1_K\circ\)`P.baseEquiv`
\(=\mathbf 1_{K_F}\) and \(\mathbf 1_{K_E}\circ\)`P.upperEquiv` \(=\mathbf 1_{K_L}\).
