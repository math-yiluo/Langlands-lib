# Detection of positive character depths by an induced torus: proof

The theorem `Langlands.Geometry.Building.torusInducedEmbeddingPositiveDepth`
proves `TorusInducedEmbeddingPositiveDepthStatement.{u}`. Let `F` be a
nonarchimedean local field and `K = UnramifiedClosure F`, which is the
abbreviation `inertiaFixedField F`. Let `T` be a `K`-torus and `Ω` the fixed
separable closure `SeparableClosure F`. The theorem gives a homomorphism
`i : T ⟶ S` into an induced torus such that the underlying scheme map of
`CommGroupScheme.groupHom i` is a closed immersion. For every real `r > 0`,
the preimage of `localTorusFiltration F S hS.isTorus r` under
`rationalPoints.map (CommGroupScheme.groupHom i)` is
`localGeometricCharacterCongruence F T r`.

## The embedding

`IsTorus.exists_mono_inducedTorus` supplies `S`, `i` and `IsInducedTorus S`.
The torus `S` is a permutation torus: the Weil restriction of the
multiplicative group along a finite product of copies of a finite Galois
splitting field of `T`. Write `j = CommGroupScheme.groupHom i`. The same
lemma shows that `j` is a monomorphism of schemes over `Spec K`.

## Closedness

Both tori are smooth by `IsTorus.smooth`, hence locally of finite type over
`Spec K`. `SplittingAssembly.isAffine_of_isTorus` makes their underlying
schemes affine. Over the affine base `Spec K` this makes both structure maps
affine, hence quasi-compact and separated. A monomorphism in the category of
schemes over `Spec K` is a monomorphism of the underlying schemes. Thus
`finiteTypeMonomorphism`, the proof of `FiniteTypeMonomorphismStatement`,
applies to `j`. It gives `IsClosedImmersion j.hom.hom.left`.

## The subgroup equality

Fix `r > 0` and write `ω = algebraicExtensionAddValuation F Ω`. Let `L_S`
be the splitting field chosen by `localTorusSplittingData F S hS.isTorus`.
The lemma `localTorusFiltration_eq_of_splitting` identifies
`localTorusFiltration F S hS.isTorus` with
`localTorusFiltrationAtSplitting F L_S S`. Since `S` is induced and `r > 0`,
`localTorusFiltrationAtSplitting_eq_geometric_of_induced` identifies its
term at `r` with `localGeometricCharacterCongruence F S r`. Both character
subgroups are `extendedCharacterCongruence K Ω ω _ r`, so it remains to
compare the two extended character congruences along `j`.

- *The geometric subgroup of `T` lies in the preimage.*
  `map_extendedCharacterCongruence_le` says that `j` maps
  `extendedCharacterCongruence K Ω ω T.toGrp r` into the corresponding
  subgroup of `S`. `Subgroup.map_le_iff_le_comap` turns this into the
  inclusion in the preimage.
- *The preimage lies in the geometric subgroup of `T`.* Let `x` be a
  rational point of `T` whose image under `j` lies in the subgroup of
  `S`. `rationalExtend_map` rewrites the extension of that image to `Ω` as
  the image of the extension of `x` under the base change `j_Ω` of `j`.
  Hence `ω(ψ(j_Ω(x_Ω)) - 1) ≥ r` for every character `ψ` of `S_Ω`.
  Base change along `Spec Ω → Spec K` is a pullback, so `j_Ω` is again a
  monomorphism of the underlying schemes. The splitting data of `T` and `S`
  give split base changes to `Ω` by `IsSplitTorus.baseChange_fieldTower`.
  `IsSplitTorus.characterRestrict_surjective_of_mono` then writes every
  character `χ` of `T_Ω` as the restriction of a character `ψ` of `S_Ω`
  along `j_Ω`. `rationalCharacterEval_characterRestrict` gives
  `χ(x_Ω) = ψ(j_Ω(x_Ω))`. Hence `ω(χ(x_Ω) - 1) ≥ r` for every `χ`, which
  is membership of `x` in `localGeometricCharacterCongruence F T r`.

## Comparison with the source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), use the
adjunction `T → R_{L/K}(T_L)` for a finite Galois splitting field `L`. This
map is a closed immersion by Fact A.3.20 (printed p. 602, PDF p. 633), and
it appears in the proof of Lemma B.4.7 (printed pp. 662–663, PDF
pp. 693–694). In the proof of Proposition B.10.1 (printed pp. 686–687,
PDF pp. 717–718), the surjectivity of `X^*(S) → X^*(T)` gives
`U_r = T(K) ∩ S^std_r(O)`. Lemma B.10.4 (printed p. 687, PDF p. 718)
combines this comparison with functoriality along the same adjunction.

The Lean proof uses a different induced target and argument. Its target is
the permutation torus of `IsTorus.exists_mono_inducedTorus`, which receives
a monomorphism from `T`. Closedness follows from the general theorem that
monomorphisms of finite-type separated field groups are closed immersions,
not from the Weil restriction adjunction. The character comparison is made
after base change to the fixed separable closure, where both tori split.
