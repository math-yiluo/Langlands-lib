# Corresponding classes of the ordinary and twisted elementary sets

This module matches the conjugacy classes meeting the ordinary elementary set
`(K_F ∩ M_F) t` with the twisted conjugacy classes meeting the twisted
elementary set `(K_L ∩ M_L) u`. It combines Labesse's Lemmas 1 and 2 with
Kottwitz's fixed-point correspondence on the Kottwitz level of an
`ElementaryLeviLevel`.

The first lemmas are general.

- `isStablyConjugate_of_isTwistedConjugate` and
  `isNormOf_of_isTwistedConjugate`: stable conjugacy to `γ` and being a norm
  of `γ` are invariant under ordinary, respectively twisted, conjugation.
- `exists_isTwistedConjugate_of_mem_elementarySupport`: if a twisted conjugate
  of `x` lies in the `K`-saturation `elementarySupport K M t σ` of `(K ∩ M) t`,
  then `x` is twisted conjugate to some `m t` with `m ∈ K ∩ M`.

For an elementary Levi level `L`, `isTwistedConjugate_fixedF_of` reads Lemma 1
in the fixed-point group. If two integral elements `m₀ t` and `m₀' t` are
conjugate in the ordinary group, then the fixed-point images of `m₀` and `m₀'`
are conjugate in the large group. The conjugator lies in the Levi by
`leviDescent_base` and commutes with `t`. `isTwistedConjugate_fixedL_of` is the
twisted analogue, from Lemma 2 (`leviDescent_upper`).

`ElementaryCorrespond m₀ m₁` says that `m₀ ∈ K_F` and `m₁ ∈ K_L`, and that the
fixed-point images of `m₀` and `m₁` correspond in Kottwitz's sense. Kottwitz's
fixed-point correspondence `kottwitzFixedPointCorrespondence` gives the
following.

- `exists_correspond_of_base` and `exists_correspond_of_upper`: every integral
  ordinary Levi component has a corresponding integral twisted one, and
  conversely.
- `isTwistedConjugate_iff`: for two corresponding pairs, `m₀ t` and `m₀' t` are
  conjugate in the ordinary group exactly when `m₁ u` and `m₁' u` are
  `σ`-conjugate in the upper group.
- `ElementaryCorrespond.isNormOf_iff`: for regular semisimple `γ`, `m₁ u` is a
  norm of `γ` exactly when `γ` is stably conjugate to `m₀ t`
  (`isNormOf_iff_isStablyConjugate` of `ElementaryLeviCharts`).

J.-P. Labesse, *Fonctions élémentaires et lemme fondamental pour le changement
de base stable*, Duke Math. J. **61** (1990), §2, printed pp. 521–522, Lemmas 1–2
and the proof of Proposition 3. `labesse-1990-fonctions-elementaires`, SHA-256
`ed3c59b43f7e2c6f32efe820c599801ee196cd7c699626771216b5e8316eff5f`.
R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio
Math. **60** (1986), §1, printed pp. 240–241.
`kottwitz-1986-base-change-unit-elements`, SHA-256
`c1fbf6cf746b2d12fd1a0c3e6798f5346faa7d3efbb5dc5e6a8f18fb2376d670`.
