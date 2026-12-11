# The correspondence on the supported regular similitude classes in the field case

Notation as in `Langlands.BaseChange.Unitary.SimilitudeFieldOrbitalComparison`: \(D\) an
`UnramifiedSimilitudeDatum F n` with base similitudes \(G_F\) (`D.base.G`), extended similitudes
\(G_L\) (`D.upper.G`) and twisting automorphism \(\theta\) (`D.action`), and \(P\) a
`FieldCompletedCoordinates D` with Kottwitz level `P.level`, twist `P.twist` and the homeomorphic
group isomorphisms `P.baseEquiv : D.base.G ≃ₜ* P.level.G`, `P.upperEquiv : D.upper.G ≃ₜ* P.level.GE`.

R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio Math. 60 (1986),
§1–§3, printed pp. 240–248 (`kottwitz-1986-base-change-unit-elements`), shows that his
correspondence between elements \(\gamma\) of the level group with a fixed coset and elements
\(\delta\) of the extended group with a twisted fixed coset is single-valued up to conjugacy and
twisted conjugacy, and exists in both directions. The Library records this as
`kottwitzFixedPointCorrespondence`. In the stable fundamental lemma for unitary similitude
groups, a regular semisimple \(\gamma\in G_F\) contributes two families of classes:

- the conjugacy classes in its stable class \(\{x : x \text{ stably conjugate to } \gamma\}\);
- the \(\theta\)-twisted conjugacy classes of the \(\delta\in G_L\) of norm \(\gamma\)
  (`D.IsNormOf γ δ`).

Only classes meeting the hyperspecial units contribute to the unit orbital integrals. This file
shows that the correspondence pairs these supported classes bijectively. It plays the role that
`Langlands.BaseChange.Unitary.RegularUnitCorrespondence` plays for unitary groups, and its proof
is the proof given there.

## Statements

- `KottwitzLevel.exists_supportedRepresentativesEquiv L t eG eH θ hθ KG KH hKG hKH hXY hYX rG
  rH`: let \(L\) be a Kottwitz level with twist \(t\), and let \(e_G : G\cong L.G\) and
  \(e_H : H\cong L.G_E\) be group isomorphisms with \(e_H\circ\theta=\theta_t\circ e_H\)
  (`hθ`, with \(\theta_t\) = `L.thetaHom t`). Suppose \(e_G\) and \(e_H\) carry subgroups
  \(K_G\), \(K_H\) onto \(L.K\), \(L.K_E\) (`hKG`, `hKH`). Let \(X\subseteq G\) and
  \(Y\subseteq H\) be sets such that whenever \(e_G(x)\) corresponds to \(e_H(\delta)\), \(x\in X\)
  if and only if \(\delta\in Y\) (`hXY`, `hYX`). Then for representatives `rG` of the conjugacy
  classes in \(X\) and `rH` of the \(\theta\)-twisted classes in \(Y\) there is a bijection
  \(e\) between the indices \(i\) with \(K_G\) having a coset fixed by the twisted centralizer
  of `rG.rep i` and the indices \(j\) with the same property for `rH.rep j` and \(K_H\). For
  every \(i\), \(e_G(\)`rG.rep i`\()\) corresponds to \(e_H(\)`rH.rep (e i)`\()\).
- `P.supportedRegularRepresentativesEquiv γ rG rH`: the case \(e_G\) = `P.baseEquiv`,
  \(e_H\) = `P.upperEquiv`, \(\theta\) = `D.action`, \(K_G\), \(K_H\) the hyperspecial units
  `D.base.K.subgroup`, `D.upper.K.subgroup`, \(X\) the stable class of \(\gamma\) and \(Y\) the
  set of \(\delta\) of norm \(\gamma\). It gives a bijection \(e\) of the supported indices with
  `P.level.corresponds P.twist (P.baseEquiv (rG.rep i)) (P.upperEquiv (rH.rep (e i)))`. Here
  \(\gamma\) is any base similitude.

## Proof

A coset \(zK\) is fixed by the twisted centralizer of \(x\) exactly when the twisted conjugate
\(z^{-1}x\,\theta(z)\) lies in \(K\), so a fixed coset exists if and only if some twisted
conjugate of \(x\) lies in \(K\). Group isomorphisms intertwining the twistings preserve twisted
conjugation, so they preserve this property and twisted conjugacy.

For the general statement, let \(R(x,\delta)\) say that \(e_G(x)\) corresponds to
\(e_H(\delta)\). Corresponding elements have isomorphic sets of fixed cosets (the first
statement of `kottwitzFixedPointCorrespondence`), so \(x\) is supported if and only if \(\delta\)
is.

- Forward: for a supported index \(i\), existence gives a \(\delta\) corresponding to
  `rG.rep i`, and \(\delta\in Y\) by `hXY`. So \(\delta\) is a twisted conjugate of some `rH.rep j`,
  and since the correspondence is unchanged under twisted conjugation, `rG.rep i` corresponds to
  `rH.rep j`, which is then supported.
- Backward: symmetrically, using `hYX`, every supported \(j\) is reached from a supported \(i\).

Choosing \(j\) for each \(i\) gives a map \(f\). It is injective: if \(f(i)=f(i')\), then
`rG.rep i` and `rG.rep i'` correspond to the same element, so they are conjugate, and distinct
representatives are not conjugate. It is surjective by the backward step and single-valuedness
on the twisted side.

For the similitude case, `P.upperEquiv_actionHom` gives the intertwining and
`P.baseEquiv_mem_level`, `P.upperEquiv_mem_level` the levels. If \(c\) witnesses the
correspondence of `P.baseEquiv x` and `P.upperEquiv δ`, then \(x\) is a norm of \(\delta\)
(`P.isNormOf_of_correspondsThrough`). If moreover \(x\) is stably conjugate to \(\gamma\), then
\(\gamma\) is a norm of \(\delta\) (`D.isNormOf_of_isStablyConjugate`). Conversely, if
\(\gamma\) is a norm of \(\delta\), then \(x\) and \(\gamma\) are stably conjugate
(`D.isStablyConjugate_of_isNormOf`).
