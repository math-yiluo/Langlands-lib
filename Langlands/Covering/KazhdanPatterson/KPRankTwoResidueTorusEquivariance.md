# Torus equivariance of the Whittaker coefficients of residues for the Hilbert-symbol cover

The module `KPRankTwoResidueTorusEquivariance` proves the equivariance part of
Kazhdan–Patterson Theorem II.3.1 b) (*Metaplectic forms*, pp. 130–131) for the Whittaker
coefficients of an isotypic space of residues. It works over the rank-two adelic cover
\(D_0\) built with the Hilbert symbol, with \(c = 0\)
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 …`). It combines three results:

* the global chain `apply_eq_mul_apply_of_forall_localPowerTorus` (module
  `KPRankTwoTorusPlaceChain`);
* the single-place equivariance at an arbitrary finite place,
  `exists_pos_borelWhittakerCoefficient_mul_kpFinitePlaceAdelicEmbedding` (module
  `KPRankTwoThetaPlaceEquivariance`);
* the single-place equivariance at an unramified place,
  `borelWhittakerCoefficient_mul_kpFinitePlaceAdelicEmbedding_of_unramified_of_norm_le_one`
  (module `KPRankTwoUnramifiedPlaceEquivariance`). That result takes KP Proposition I.4.3
  (`KPExceptionalSphericalAveragingStatement`) as a hypothesis, and so does the main theorem
  here. This module does not prove it.

Notation as in those modules: \(\sigma_v\) is the local cocycle at the finite place \(v\),
\(e_v\) the cover equivalence `WeilHilbertSymbol.kpFinitePlaceCoverEquiv`, \(j_v\) the
embedding `WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding` of the local cover into the adelic
cover, and \(\tilde H_{n,\mathbb A}\) is `kpPowerCenterPreimage D₀ 0`. \(W(\varphi)\) is
`borelWhittakerCoefficient U ψ φ`, \({}^{w_0}\omega\) is `kpEisensteinWeylCharacter` at
`Fin.revPerm`, and \(\delta_B^{1/2}\) is `borelHalfModulus`.

## Local elements over diagonal matrices of `n`-th powers

`exists_center_kpFinitePlaceAdelicEmbedding_eq_of_mem_localPowerTorus`. Let \(y\) be an element
of the cover of \(D_0\) at a finite place \(v\) lying over a diagonal matrix of \(n\)-th powers
(`KPRankTwoWhittakerExtension.localPowerTorus`). Then \(z = e_v(y)\) is a central element of the
covered torus of the local theory (`Subgroup.center (leviPreimage (BlockShape.singletons 2) σv)`).
There is a \(t\) with \(t^n\) equal to the torus coordinates of \(z\) (`torusUnits`), and
\(j_v(z)\) is the single-place insertion of \(y\) into the adelic cover.

Proof. The diagonal of \(n\)-th powers lies in `torusScalarPowerSubgroup 0 n 2`
(`KPRankTwoWhittakerExtension.mem_torusScalarPowerSubgroup_two_zero_iff`). So \(y\) lies in
`kpLocalPowerCenterPreimage D₀ 0`, which commutes with the local covered torus
(`WeilHilbertSymbol.commute_of_mem_kpLocalPowerCenterPreimage`). The cover equivalence carries the
covered torus of \(D_0\) at \(v\) onto that of the local theory
(`mem_kpLocalTorusPreimage_iff_kpFinitePlaceCoverEquiv`). Hence \(e_v(y)\) is central. It lies
over the same matrix as \(y\) (`WeilHilbertSymbol.kpFinitePlaceCoverEquiv_right`), so its torus
coordinates are the \(n\)-th powers (`torusUnits_eq_iff`).

## Global equivariance

`exists_forall_borelWhittakerCoefficient_eq_mul_of_kpPowerCenter`. Hypotheses:

* `ω` is a continuous exceptional character of \(\tilde H_{n,\mathbb A}\) equal to `ε` on the
  coefficients, and the projections of the local covers are local homeomorphisms;
* `W'` is a space of continuous functions on the adelic cover, left invariant under `σ`, isotypic
  of type \(V_0(\omega_v)\) at every finite place (`IsKPFinitePlaceExceptionalIsotypic`), and
  \(\varphi \in W'\);
* `hφgen`: \(\varphi(e\,a) = \varepsilon(a)\varphi(e)\) for every coefficient \(a\);
* `hφlev`: \(\varphi\) has finite level (`HasFiniteLevel`);
* `hsph`: KP Proposition I.4.3 (`KPExceptionalSphericalAveragingStatement`);
* `S` is a finite set of finite places such that at every \(v \notin S\): the place is tame;
  `ω` is trivial on the elements \(j_v(x)\) with \(e_v^{-1}(x)\) in the lifted level at \(v\);
  \(\varphi\) is right invariant under those \(j_v(x)\); and \(\psi\) is trivial on the
  integers of \(K_v\).

Conclusion: there are constants \(C_v > 0\), equal to \(1\) off \(S\), with the following
property. Let \(h_1, h_2\) be covered torus elements with trivial archimedean projection,
\(d = h_1 h_2^{-1} \in \tilde H_{n,\mathbb A}\), and root norms \(|\cdot_{00}/\cdot_{11}|_v\) at
most \(C_v\) at every finite place. Then
\[
  W(\varphi)(h_1) = {}^{w_0}\omega(d)\,\delta_B^{1/2}(d)\,W(\varphi)(h_2).
\]
This is the equivariance clause of `HasKPRankTwoWhittakerResidueProperties` for
\(\rho = W(\varphi)\).

Proof. The chain applies to \(W = W(\varphi)\) and the character
\(\chi = {}^{w_0}\omega\cdot\delta_B^{1/2}\) of \(\tilde H_{n,\mathbb A}\).

* \(\tilde H_{n,\mathbb A}\) is central in the covered torus
  (`kpPowerCenterPreimage_commute_of_hcoeff`).
* \(\chi\) is continuous. \({}^{w_0}\omega(m) = \omega(x^{-1} m x)\) for the Weyl element
  \(x = \sigma(w_0)\) (`isConjugateCharacter_iff_kpEisensteinWeylCharacter`,
  `IsConjugateCharacter.apply_eq`), and conjugation is continuous. \(\delta_B^{1/2}\) is
  continuous on \(\tilde H_{n,\mathbb A}\) (`continuous_borelHalfModulus_of_le_borelTorusPreimage`).
  So \(\chi\) is trivial on the lifted levels away from a finite set of places
  (`exists_finset_character_eq_one_on_liftedLevelAway`).
* On a coefficient \(a\), \({}^{w_0}\omega(a) = \omega(a) = \varepsilon(a)\) because \(a\) is
  central, and \(\delta_B^{1/2}(a) = 1\) because \(a\) lies over the identity
  (`borelHalfModulus_eq_one_of_map_eq_rational`).
* \(W(\varphi)\) is genuine: right translation by \(a\) commutes with the Whittaker coefficient
  (`borelWhittakerCoefficient_mul_right`), and the coefficient is homogeneous
  (`borelWhittakerCoefficient_smul`, with the Borel lift `borelUnipotentSplitting`).
* \(W(\varphi)\) is right invariant under the lifted levels away from a finite set, because
  \(\varphi\) is (`exists_finset_forall_mem_liftedLevelAway_mul_eq_of_hasFiniteLevel`).
* The single-place step at \(v\): given \(y\) over a diagonal matrix of \(n\)-th powers, take
  \(z\) and \(t\) from `exists_center_kpFinitePlaceAdelicEmbedding_eq_of_mem_localPowerTorus`. The
  root norm condition is the norm condition of the single-place results
  (`norm_kpAdeleEval_div_eq_kpRankTwoFiniteRootNorm`). The off-diagonal entries vanish
  (`kpNumberFieldAdelicProjection_apply_eq_zero_of_ne`). For \(v \in S\), \(C_v\) is the constant
  \(c_0 > 0\) given by the result at an arbitrary finite place. For \(v \notin S\), \(C_v = 1\)
  and the unramified result applies.
