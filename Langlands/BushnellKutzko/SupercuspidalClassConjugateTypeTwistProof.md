# Supercuspidal classes containing conjugate maximal simple types are unramified twists: proof

Module `Langlands.BushnellKutzko.SupercuspidalClassConjugateTypeTwistProof`, namespace
`Langlands.BushnellKutzko`.

The module proves `SupercuspidalClassConjugateTypeTwistStatement` from
`Langlands.BushnellKutzko.SupercuspidalClassConjugateTypeTwistStatement`:

```
theorem supercuspidalClassConjugateTypeTwist :
    SupercuspidalClassConjugateTypeTwistStatement.{uK, uV, uT}
```

Let `K` be a p-adic field and `x = (J, λ)` a pair of `glMaximalSimpleTypesAt (k + 1) K t m`
(`t, m ≥ 1`) or of `glMaximalLevelZeroSimpleTypes (k + 1) K`, and let `x' = (J', λ')` be
`GL_{k+1}(K)`-conjugate to `x` (`AreConjugatePairs`). If supercuspidal classes `π` and `π'`
of the class space `Correspondence.SupercuspidalAutomorphicClass K k.succPNat` contain `x`
and `x'` (`SupercuspidalClassContainsType`), then `π'` is
`Henniart.Numerical.supercuspidalUnramifiedTwist K k z π` for some `z : ℂˣ`. The universes
`uK` of the field, `uV` of the class carriers and `uT` of the pair carriers are independent.
The mathematical input is the last assertion of C. J. Bushnell and P. C. Kutzko, *The
admissible dual of GL(N) via compact open subgroups* (1993), (6.2.3), printed p. 204
(literature ID `bushnell-kutzko-1993-admissible-dual-gln`), in the form of the Library
theorem `maximalSimpleTypeUnramifiedOrbit`, which proves
`MaximalSimpleTypeUnramifiedOrbitStatement`.

The field `K.Carrier` carries the topology, the valuative relation and the local field
structure of `K.canonicalTopologicalData`, installed as local instances under names specific
to this module, as in the statement module.

## Auxiliary results

* `containsType_of_areConjugatePairs`. Let `G` be a topological group, `(J, ρ)` and
  `(J', ρ')` pairs of a subgroup and a smooth complex representation of it, with
  `AreConjugatePairs ρ ρ'`, and let `π` be a smooth representation of `G` containing
  `(J', ρ')`. Then `π` contains `(J, ρ)`. The conjugacy gives `g ∈ G`, an equality
  `gJg⁻¹ = J'` and an equivalence `e` from `conjRepresentation g ρ`, transported to `J'`
  along this equality, to `ρ'`. For `j ∈ J` let `c(j) ∈ J'` be `gjg⁻¹`; then
  `e(ρ(j)v) = ρ'(c(j))(e v)` (`conjRepresentation_conjSubgroupEquiv`). Given a nonzero
  `J'`-map `f : ρ' → π`, the linear map `v ↦ π(g⁻¹)(f(e v))` is a `J`-map from `ρ` to `π`,
  because `g⁻¹(gjg⁻¹) = jg⁻¹`. It is nonzero: if it vanished, then for every `w`, applying it
  to `e⁻¹ w` and then `π(g)` would give `f w = 0`.
* `exists_glSimpleTypeData_period_eq_one`. A pair of `glMaximalSimpleTypesAt N F t m` or of
  `glMaximalLevelZeroSimpleTypes N F` has data `d : GLSimpleTypeData ψF x.2` with
  `d.period = 1`: the positive-depth data `.positiveDepth S q 1` for the character `ψF` of
  the membership, and the level-zero data `.levelZero L 1` for the trivial character, which
  the level-zero data do not involve.
* `isUnramifiedCharacter_of_isUnramifiedQuasicharacter`. A quasicharacter `χ` of `K^×`
  trivial on `𝒪_K^×` (`IsUnramifiedQuasicharacter`) is trivial on the kernel of the
  normalized absolute value (`IsUnramifiedCharacter` of `K.canonicalTopologicalData`): an
  element `a` with `|a| = 1` has valuation `1`
  (`normalizedAbs_eq_one_iff_valuation_eq_one`), so `a` and `a⁻¹` lie in `𝒪_K` and `a` is
  the image of a unit of `𝒪_K`.

## The proof of `supercuspidalClassConjugateTypeTwist`

1. `exists_glSimpleTypeData_period_eq_one` gives `ψF` and data `d` of period one for `x`.
2. The containments give supercuspidal representatives `A` of `π` and `A'` of `π'` with
   `ContainsType A.obj x.2` and `ContainsType A'.obj x'.2`.
3. By `containsType_of_areConjugatePairs`, `A'.obj` contains `x.2` as well.
4. `A.obj` and `A'.obj` are irreducible (the first component of the supercuspidal property).
   `maximalSimpleTypeUnramifiedOrbit` at `F = K.Carrier`, `n = k + 1`, `ρ = x.2` and `d`
   gives an unramified `χ` and an equivalence `A'.obj ≅ unramifiedTwist A.obj χ hχ`.
5. By the previous auxiliary result and `eq_unramifiedCharacter`, `χ` is
   `K.canonicalTopologicalData.unramifiedCharacter z` with `z = χ(ϖ)`, `ϖ` the uniformizer
   unit of `K.canonicalTopologicalData`, that is, `a ↦ z ^ ord(a)`. Then `χ ∘ det` is
   `determinantUnramifiedCharacter (k + 1) z` by definition, and `unramifiedTwist A.obj χ hχ`
   is the underlying object of the supercuspidal twist of `A` by this character, which
   `supercuspidalUnramifiedTwist K k z` applies to the class of `A`. The inverse of the
   equivalence of step 4 is an isomorphism from this twist to `A'`
   (`SmoothRep.mkIso`, `GeneralLinear.SupercuspidalRep.isoMk`), so the twisted class is the
   class of `A'`, which is `π'`.
