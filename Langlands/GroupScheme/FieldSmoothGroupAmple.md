# Ample line bundles on smooth group schemes over fields

## Statement

`FieldSmoothGroupAmpleStatement` says: for a field `k` and an actual group scheme `G` over
`Spec k`, if the structure morphism `G.X.hom` is smooth, separated and quasi-compact, then the
underlying scheme `G.X.left` has an ample line bundle `L` (`LineBundle.IsAmple`). The theorem
`fieldSmoothGroupAmple` proves it. All schemes and fields lie in one universe `u`.

The module also proves the steps separately:

- `exists_isAmple_of_smooth_of_isSepClosed`: the same conclusion when `k` is separably
  closed;
- `exists_isAmple_intermediateField_of_quasiCompact`: for a field `K`, an algebraic
  extension `Ω / K` and a morphism `p : X ⟶ Spec K` that is quasi-compact and
  quasi-separated, if the base change of `X` to `Ω` has an ample line bundle, then so does the
  base change of `X` to some finite-dimensional intermediate field `K ⊆ E ⊆ Ω`;
- `exists_isAmple_of_smooth`: the general case, with the hypotheses as instances.

## Proof

### Separably closed fields

Let `k` be separably closed and `X = G.X.left`.

1. Finiteness and normality. `X` is locally of finite type over a field, hence locally
   noetherian, and quasi-compact, hence noetherian; it is separated. Its local rings are
   regular (`Smooth.isRegularLocalRing_stalkFLT`), hence domains and unique factorization
   domains (`Langlands.CommutativeAlgebra.regularLocalFactorial`), hence integrally closed.
2. A dense affine open. The generic points of the irreducible components of `X`
   (`fibreGenericPoints`, a finite set) have local rings that are fields, since `X` is
   reduced. `normalCodimensionOneAffineNeighbourhood` (BLR §6.4 Lemma 4) gives an affine open
   `U` containing them; it is dense.
3. The divisor. The complement of `U` with its reduced structure is an effective Cartier
   divisor `D` (`denseAffineComplement_isEffectiveCartierIdeal`, which uses that the local
   rings are factorial), with support `X \ U`.
4. A geometrically integral neighbourhood of the unit. The unit lies in an integral open
   subscheme (`integralComponentOpen`) and hence in an affine open `W` of it. `W` is
   integral, smooth over `k`, has the rational point given by the unit, and its fibre over
   the one point of `Spec k` is all of `W`, which is connected. So `W` is geometrically
   integral over `k` (`geometricallyIntegral_of_smooth_connectedFibres_section`).
5. Translations. Rational points are dense in `X` because `k` is separably closed
   (`hasDenseRationalPoints_of_smooth_of_isSepClosed`). For every point `x`,
   `SymmetricTranslation.exists_symmetric_mulRight_of_dense` therefore gives a rational
   point `a` in `W` such that the right translates of `x` by `a` and by `a⁻¹` both lie in
   `U`. Since `a` comes from `W`, `exists_symmetricTranslationPower_of_field` (with the
   identity of `G`) gives `n > 0` and an isomorphism between
   `(t_a^* O(D))^{⊗ n} ⊗ (t_{a⁻¹}^* O(D))^{⊗ n}` and `O(D)^{⊗ 2n}`, where `t_a` is right
   translation by `a`.
6. Ampleness. `EffectiveCartierDivisor.isAmple_of_symmetric_translates` turns these
   translates into the ampleness of the line bundle `O(D)`.

### Arbitrary fields

1. Spreading. `exists_isAmple_intermediateField_of_quasiCompact` uses the argument of the
   Library's `algebraicExtensionAmpleExistenceSpreading`, which assumes `p` proper, with only
   quasi-compactness and quasi-separatedness of `p`. Those are the only properties of `p`
   that the limit lemmas need (compactness and quasi-separatedness of the base changes to
   finite intermediate fields, in `IntermediateFieldBaseChangeLimit`). Finitely many sections
   of one tensor power of the ample bundle cover the base change to `Ω` and have affine
   non-vanishing loci (`exists_trivializationOpen_eq_of_dvd`). The limit statement
   `exists_lineBundle_of_isLimit` descends them, with these properties, to a finite stage
   `E`.
2. Descent. For the separable closure `Ω` of `k`, the base change of `G` to `Ω` is again
   smooth, separated and quasi-compact. The separably closed case gives an ample bundle on
   `X ×_k Ω`, the spreading step gives one on `X ×_k E` for a finite extension `E / k`, and
   `finiteFieldExtensionAmpleExistenceDescent` gives one on `X`.

## Provenance

This is the field case of Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.4
Theorem 1, printed p. 153 (PDF p. 160): a smooth, separated group scheme of finite type over a
Dedekind scheme (here the spectrum of a field) is quasi-projective, which over a field means
that it has an ample line bundle. The separably closed case follows the proof of §6.4
Proposition 2, printed pp. 153-154 (PDF pp. 160-161): the line bundle of a divisor with
affine complement is ample once that complement meets every orbit, shown with translates
`gU ∩ g⁻¹U` and the theorem of the square. The Lean proof uses an `n`-th power form of the
theorem of the square (`exists_symmetricTranslationPower_of_field`). The dense affine open
comes from §6.4 Lemma 4, printed p. 155 (PDF p. 162). BLR reduce to a strictly henselian base
because ampleness descends along faithfully flat quasi-compact base change (EGA IV 2.7.2).
The Lean proof instead spreads the ample bundle from the separable closure to a finite
extension and then uses descent of ample existence along finite field extensions. The
literature ID is `bosch-lutkebohmert-raynaud-1990-neron-models` and the retained file SHA-256
is `16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
