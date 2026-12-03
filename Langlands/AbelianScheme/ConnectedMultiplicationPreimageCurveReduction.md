# Curves with connected preimages from Bertini's theorem and connectedness of ample divisors

Lean module: `Langlands.AbelianScheme.ConnectedMultiplicationPreimageCurveReduction`,
namespace `Langlands.AbelianScheme`.

The module derives
`Langlands.AbelianScheme.ConnectedMultiplicationPreimageCurveStatement` from two hypotheses.

- `hA : Langlands.AlgebraicGeometry.Picard.InfiniteFieldBertiniSmoothSectionStatement` gives
  Bertini's theorem over an infinite field. For a smooth proper `k`-scheme `X` of relative
  dimension `d + 1` with an ample line bundle `L`, it gives a section `s` of `L ^ n` with `n ≥ 1`
  and a closed immersion `j : Y ⟶ X` whose image equals the vanishing locus of `s` and whose
  source is smooth over `k` of relative dimension `d`.
- `hB : Langlands.AlgebraicGeometry.Picard.AmpleDivisorGeometricallyConnectedStatement`
  applies to a smooth proper geometrically connected `k`-scheme `W` of relative dimension
  `d + 2` over any field `k`. For a section `t` of a positive power of an ample line bundle
  on `W` and a closed immersion `j : Y ⟶ W` whose image equals the entire vanishing locus
  of `t`, it gives geometric connectedness of `Y` over `k`.

Curves are `IsSmoothProperCurve` from `Langlands.AbelianScheme.CurveAlbanese`: smooth of
relative dimension one, proper and geometrically connected.

Composition is diagrammatic: `j ≫ p` is `p ∘ j`.

## Declarations

- `geometricallyConnected_finite_preimage_of_ampleDivisor hB p π j d L hL n hn s hrange`:
  let `p : X ⟶ Spec k`, let `π : W ⟶ X` be finite with `π ≫ p` smooth of relative dimension
  `d + 2`, proper and geometrically connected, let `L` be ample on `X`, `s` a section of
  `L ^ n` with `n ≥ 1`, and `j : Y ⟶ X` a closed immersion onto the complement of the
  generation locus `X_s`. Then `pullback.snd π j ≫ j ≫ p`, the structure morphism of the
  preimage `W ×_X Y`, is geometrically connected.

  Proof. The pullback `π^* L` is ample by `quasiFiniteAmplePullback` (a finite morphism is
  quasi-finite, separated and of finite type). The first projection
  `pullback.fst π j : W ×_X Y ⟶ W` is a closed immersion with image `π⁻¹(range j)`
  (`Scheme.Pullback.range_fst`), and `π⁻¹(X_s)` is the generation locus of the pulled-back
  section `L.pullbackPowSection π s` (`LineBundle.sectionOpen_pullbackPowSection`), so its
  image is the vanishing locus of that section. `hB` applied to `W`, `π^* L` and this section
  shows that `pullback.fst π j ≫ π ≫ p` is geometrically connected, and this morphism equals
  `pullback.snd π j ≫ j ≫ p` by the pullback square.

- `exists_curve_of_bertini_of_ampleDivisorConnected hA hB k d`: for an infinite field `k` and
  every `p : X ⟶ Spec k` smooth of relative dimension `d + 1`, proper and geometrically
  connected, with an ample line bundle on `X`, there are a curve `c : C ⟶ Spec k` with
  `IsSmoothProperCurve c` and a morphism `i : C ⟶ X` with `i ≫ p = c` such that, for every
  finite étale `π : W ⟶ X` with `π ≫ p` geometrically connected, the morphism
  `pullback.snd π i ≫ c` is geometrically connected.

  Proof, by induction on `d`. For `d = 0`, take `C = X`, `c = p` and `i` the identity; the
  preimage `W ×_X X` is isomorphic to `W` over `k`, and geometric connectedness is unchanged
  by precomposing with an isomorphism. For `d + 1`, `hA` gives `n ≥ 1`, a section `s` of
  `L ^ n` and a closed immersion `j : Y ⟶ X` onto the vanishing locus of `s` with `j ≫ p`
  smooth of relative dimension `d + 1`. By `hB` applied to `X`, which is smooth of relative
  dimension `d + 2`, `j ≫ p` is geometrically connected; it is proper as
  a closed immersion followed by a proper morphism, and `j^* L` is ample by
  `closedImmersionPullbackAmple`. The induction hypothesis applied to `Y` gives `C`, `c` and
  `i₀ : C ⟶ Y`; put `i = i₀ ≫ j`. Given a finite étale `π : W ⟶ X` with `π ≫ p`
  geometrically connected, `π ≫ p` is smooth of relative dimension `0 + (d + 2)` (étale
  followed by smooth) and proper, so the first declaration shows that `W ×_X Y` is
  geometrically connected over `k`. The second projection `W ×_X Y ⟶ Y` is finite and étale
  as a base change of `π`, so the induction hypothesis applies to it. Finally
  `(W ×_X Y) ×_Y C` is isomorphic to `W ×_X C` over `C`
  (`pullbackLeftPullbackSndIso_hom_snd`), which gives the conclusion for `π`.

- `isSmoothProperCurve_projectiveLine k`: for a field `k`, the projective line
  `Langlands.AlgebraicGeometry.projectiveSpaceToSpec k 1` is a smooth proper geometrically
  connected curve. The three properties are the instances
  `smoothOfRelativeDimension_projectiveSpaceToSpec` and
  `geometricallyConnected_projectiveSpaceToSpec` of
  `Langlands.AlgebraicGeometry.ProjectiveSpace.SmoothGeometricallyConnected` and
  `Langlands.AlgebraicGeometry.projectiveSpaceToSpec_isProper`.

- `connectedMultiplicationPreimageCurve_of_bertini_of_ampleDivisorConnected hA hB`: the
  target proposition.

  Proof. Let `A` be an abelian variety over the infinite field `k`. Its total space is
  connected, so it is smooth of some relative dimension `d` over `k`
  (`Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension`).

  If `d = 0`, the structure morphism is étale, connected and has the unit section, so it is an
  isomorphism (`Langlands.AlgebraicGeometry.isIso_of_connected_etale_section`). Take the
  projective line `c : C ⟶ Spec k` (`isSmoothProperCurve_projectiveLine`) and `i = c ≫ e`,
  where `e` is the unit section. Every
  multiplication by `n` is then an endomorphism of `A` over `Spec k ≅ A`, hence the identity,
  so the preimage `A ×_{[n], A, i} C` is isomorphic to `C` and is geometrically connected.

  If `d = d' + 1`, `GroupScheme.fieldAmpleExistence` gives an ample line bundle on `A`, and
  the second declaration gives `C`, `c` and `i`. For `n` with `(n : k) ≠ 0`, multiplication by
  `n` is finite (`multiplication_isFinite_of_ne_zero`) and étale
  (`multiplication_etale_of_field`), and it commutes with the structure morphism, so its
  composite with the structure morphism is geometrically connected; the second declaration
  applies to `π = [n]`.

## Provenance

The argument is that of J. S. Milne, *Jacobian varieties* (registered as
`milne-jacobian-varieties-1986-author-2021`), proof of Theorem 10.1, PDF p. 34: if
`dim A > 1`, repeated Bertini hyperplane sections cut out a nonsingular curve `C` on `A`, and
the inverse image of `C` under multiplication by `n` prime to the characteristic is
geometrically connected by Lemma 10.3. Lemma 10.3 as printed omits a hypothesis its proof
uses; the proof needs the source of the finite map to be projective of dimension at least two.
The module therefore carries the induction through the successive inverse images
`W ×_X Y`. Each is étale over a smooth hyperplane section, so it is smooth of the same
dimension, and it is geometrically connected by the previous step. Hyperplane sections are
replaced by vanishing loci of sections of powers of an ample line bundle, and Milne's
Lemma 10.2 (the pullback of an ample bundle under a finite map is ample) is
`quasiFiniteAmplePullback`. If `dim A = 1` the curve is `A` itself; if `dim A = 0`, the
projective line over `k` mapped to the origin serves.
