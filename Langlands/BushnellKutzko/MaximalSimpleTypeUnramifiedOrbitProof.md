# The unramified twist orbit of a maximal simple type: proof

Module: `Langlands.BushnellKutzko.MaximalSimpleTypeUnramifiedOrbitProof`, namespace
`Langlands.BushnellKutzko` (most results in `Langlands.BushnellKutzko.GLSimpleTypeData`).

The module proves `MaximalSimpleTypeUnramifiedOrbitStatement` from
`Langlands.BushnellKutzko.MaximalSimpleTypeUnramifiedOrbitStatement`. This is the final
assertion of C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
subgroups* (1993), (6.2.3), printed p. 204 (literature ID
`bushnell-kutzko-1993-admissible-dual-gln`). Let `π` be an irreducible smooth representation
of `GL_n(F)`, `n > 0`, containing a simple type `(J, ρ)` given by data `d` of period one. Then
an irreducible smooth `π'` contains `ρ` if and only if `π'` is equivalent to the twist
`unramifiedTwist π χ hχ` of `π` by `χ ∘ det`, for some quasicharacter `χ` of `Fˣ` trivial on
`𝒪_Fˣ`. The final theorem is

```
theorem maximalSimpleTypeUnramifiedOrbit :
    MaximalSimpleTypeUnramifiedOrbitStatement.{uF, uρ, uπ, uπ'}
```

Both kinds of data (positive depth and level zero) are covered, with independent carrier
universes for `ρ`, `π` and `π'`. Throughout, `H = d.extensionSubgroup` is the group `Eˣ J`,
and `|det|` is `(LocalFieldData.ofInstances F).determinantNorm n`, the normalized absolute
value of the determinant.

## Auxiliary results

* `Langlands.Induction.compactInducedEquiv` from `SplitStagesComparison`: compact induction `compactInduced H` from a subgroup
  carries an equivalence `σ ≅ τ` to an equivalence of the compactly induced representations.
  The maps are `compactInducedMap` applied to the equivalence and to its inverse.
* `normalizedAbsUnits_integerUnit`: an element of `𝒪_Fˣ` has normalized absolute value `1`.
  Its valuation is `1`, and `normalizedAbs_eq_one_iff_valuation_eq_one` applies.
* `IsUnramifiedQuasicharacter.apply_determinant_eq_one`: if `χ` is unramified and
  `|det g| = 1`, then `χ(det g) = 1`, because `det g` has valuation `1` and so lies in `𝒪_Fˣ`.
* `GLSimpleTypeData.isIrreducible`: for data of period one, `ρ` is irreducible. The proof
  works with `glRepresentationToAut ρ`, the type on the corresponding subgroup of
  `Aut_F(F^n)`, and transports back along `glSubgroupToAutEquiv J`
  (`representation_eq_glRepresentationToAut_comp`, `isIrreducible_comp_mulEquiv`).
  - Positive depth. The data give a representation `σ` of `J(β, 𝔄)`, trivial on
    `J¹(β, 𝔄)`, whose restriction to the unit group `U(𝔅)` of the relative lattice chain is
    equivalent to `σ₀ ∘ φ`. Here `σ₀` is an irreducible cuspidal representation of
    `GL_f(k_E)` and `φ` is the layer reduction (period one, so a single factor;
    `tensorPowerOneEquiv` removes the one-fold tensor power). `relativeCuspidalLayer` shows
    that `φ` is surjective, so `σ₀ ∘ φ` is irreducible
    (`Induction.isIrreducible_comp_of_surjective`). Hence the restriction of `σ` to `U(𝔅)` is
    irreducible, and so is `σ` (`FiniteRepresentation.SplitDegree.isIrreducible_of_comp`).
    Then `betaExtensionTwist` (BK93 (5.3.2)) makes `κ ⊗ σ` irreducible, and the type is
    pair-isomorphic to `κ ⊗ σ` (`IsPairIsomorphic.isIrreducible`).
  - Level zero. The type is pair-isomorphic to `(U(𝔄), σ₀ ∘ φ)` with `σ₀` irreducible
    cuspidal and `φ` the layer reduction (again through `tensorPowerOneEquiv`).
    `layerReduction_surjective_periodOne` shows that `φ` is surjective, so `σ₀ ∘ φ` is
    irreducible.
* `GLSimpleTypeData.exists_unramified_comp_determinant`: let `d.period = 1` and `n > 0`. Every
  homomorphism `ξ : H →* ℂˣ` trivial on `J` is the restriction to `H` of `χ ∘ det` for an
  unramified `χ`. The proof has three steps.
  1. `ξ` is trivial on `H ∩ {g : |det g| = 1}`, which is `J`
     (`extensionSubgroup_inter_determinantNorm_eq`, from
     `Langlands.BushnellKutzko.MaximalTypeExtension`).
  2. `exists_monoidHom_comp_eq` (module `Langlands.BushnellKutzko.CyclicExtensionTwist`)
     gives `ψ` on `ℝ≥0ˣ` with `ξ = ψ ∘ |det|` on `H`. This step uses that `ℂˣ` is divisible.
  3. `χ = ψ ∘ |·|` is unramified by `normalizedAbsUnits_integerUnit`.
* `GLSimpleTypeData.exists_mul_zpow`: every element of `H` is `j * w ^ k` with `j ∈ J` and
  `k ∈ ℤ`, where `w` is the image of the unit `ϖ` given by `exists_zpow_decomposition`. The
  image of `Eˣ` normalizes `J` (`extensionSubgroup_le_pairNormalizer`), so `H = J · Eˣ` as a
  set, and each unit of `E` is a unit with image in `J` times a power of `ϖ`.

## The two implications

`GLSimpleTypeData.exists_unramifiedTwist_equiv` (forward). Let `d.period = 1`, `n > 0`, and let
`π`, `π'` be irreducible and both contain `ρ`. Then
`π' ≅ unramifiedTwist π χ hχ` for some unramified `χ`. The proof has five steps.

1. Let `hnorm` and `hint` be the facts `exists_linearEquiv_conj` and
   `mem_extensionSubgroup_of_intertwines` from `MaximalTypeExtension`. Irreducible smooth
   representations are admissible (`isAdmissible_of_isIrreducible`). With these,
   `exists_inducing_subrepresentation` (module
   `Langlands.Representation.Induction.CarayolExhaustion`) gives finite-dimensional smooth
   irreducible `H`-subrepresentations `X` of `π|_H` and `X'` of `π'|_H`. Each has a nonzero
   `J`-map from `ρ`.
2. `nonempty_compactInduced_equiv_of_inducing` gives `compactInduced H X ≅ π` and
   `compactInduced H X' ≅ π'`.
3. With `w` from `exists_mul_zpow` and the automorphism of `ρ` that `hnorm` gives for `w`,
   `exists_bijective_typeMap` shows that `X|_J` and `X'|_J` are both equivalent to `ρ`. So
   they are equivalent to each other, and `X|_J` is irreducible because `ρ` is
   (`isIrreducible`).
4. Every element of `H` normalizes `J` (from `hnorm`), so `exists_twist_equiv` gives
   `ξ : H →* ℂˣ`, trivial on `J`, with `twist ξ X ≅ X'`. By
   `exists_unramified_comp_determinant`, `ξ` is the restriction of `χ ∘ det` with `χ`
   unramified.
5. The chain of equivalences is
   `π' ≅ c-Ind X' ≅ c-Ind (twist ξ X) ≅ twist (χ ∘ det) (c-Ind X) ≅ twist (χ ∘ det) π`.
   The second step is `Langlands.Induction.compactInducedEquiv`, the third is
   `Langlands.Induction.compactInductionTwistEquiv`, and the last is `twistEquiv` applied to
   `c-Ind X ≅ π`. The last representation is `unramifiedTwist π χ hχ` by definition.

`GLSimpleTypeData.containsType_of_equiv_unramifiedTwist` (reverse). If `π` contains `ρ` and
`π' ≅ unramifiedTwist π χ hχ` with `χ` unramified, then `π'` contains `ρ`. The determinant of
an element of the compact group `J` has `|det| = 1` (`determinantNorm_eq_one_of_mem_compact`),
so `χ ∘ det` is trivial on `J` (`IsUnramifiedQuasicharacter.apply_determinant_eq_one`). Hence a
nonzero `J`-map `ρ → π` is also a `J`-map into the twist. Composing it with the inverse of the
equivalence gives a nonzero `J`-map `ρ → π'`.

`maximalSimpleTypeUnramifiedOrbit` combines the two implications.

## Relation to the source

The reverse implication is the source's "one implication is obvious".

For the forward implication, BK93 first observes that the central quasicharacters of `π` and
`π'` agree on `𝒪_Fˣ`. It twists `π'` by an unramified quasicharacter so that the central
quasicharacters agree; this step takes an `n`-th root in `ℂˣ`. Then it writes `π ≅ c-Ind Λ` and
`π' ≅ c-Ind Λ'` (by (6.2.2), printed p. 203), with `Λ` and `Λ'` extensions of the same `λ_ω`
from `Fˣ J` to `Eˣ J`. Finally, (6.1.2), printed p. 200, gives `Λ' ≅ Λ ⊗ (χ ∘ det)|_{Eˣ J}`
for an unramified `χ`.

The Library's proof does not match central characters. It compares the inducing
representations on `J` alone: both restrict to `ρ` (`exists_bijective_typeMap`, the analogue
of (6.1.2)(i)), so they differ by a character of `Eˣ J` trivial on `J`
(`exists_twist_equiv`). That character is trivial on `Eˣ J ∩ ker |det| = J`. So it factors
through `|det|` and extends to `ℝ≥0ˣ`, because `ℂˣ` is divisible
(`exists_monoidHom_comp_eq`). The divisibility of `ℂˣ` plays the role of the source's choice
of an `n`-th root.
