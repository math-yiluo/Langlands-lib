# Invariance of the slope decomposition under twists and transport of structure

Lean module: `Langlands.Correspondence.Laumon.SlopeInvariance`
(namespace `Langlands.Henniart.Laumon`).

## What the module proves

`unramifiedTwistSwan : UnramifiedTwistSwanStatement.{uK, uΩ, uK', uΩ', uH, uV}` proves the
statement of `Langlands.Correspondence.Laumon.SlopeCalculus` in all universes, with no further
hypotheses. Notation is that of `Langlands.Correspondence.Laumon.Slopes`: `V_μ =
slopeSummand f A μ` for `A : FiniteRepresentation (PadicAlgCl ℓ) H` and
`f : H →* (Ω ≃ₐ[K] Ω)`, `P = localWildInertia K Ω`, `G^μ` the absolute upper groups and
`G^{μ+} = upperPlusRamificationGroup K Ω μ`. The summand `V_μ` is the space of `P`-fixed
vectors for `μ = 0`; for `μ > 0` it is the intersection of the `G^{μ+}`-fixed vectors with
the kernel of the projection to the `G^μ`-coinvariants; it is `0` for `μ < 0`. All groups act
through `f`.

1. **Twists** (`slopeSummand_twist`, `slopeSupport_twist`, `ladicSwan_twist`). If
   `χ : H →* (PadicAlgCl ℓ)ˣ` satisfies `χ h = 1` whenever `f h ∈ P`, then for every `μ` the
   summand `V_μ` of the twist `FiniteRepresentation.twist χ A` equals that of `A`, and so the
   slope sets and the Swan conductors `ladicSwan` agree. Laumon (p. 152, after (2.1.2.5))
   defines the slopes and `s(V)` of an `I`- or `G`-module through its restriction to `P`,
   which such a twist does not change; this covers unramified and tame twists.
2. **Transport of structure** (`slopeSummand_comp_semilinear`). Let `τ₀ : K ≃+* K'` preserve
   the valuation relation, let `τ : Ω ≃+* Ω'` lie over `τ₀`, and let
   `c : (Ω ≃ₐ[K] Ω) ≃* (Ω' ≃ₐ[K'] Ω')` satisfy `c σ (τ x) = τ (σ x)`. For every
   `f' : H →* (Ω' ≃ₐ[K'] Ω')`, every `A` and every `μ`, the summand `V_μ` computed over `K`
   through `c⁻¹ ∘ f'` equals the one computed over `K'` through `f'`.

The module also proves `map_upperPlusRamificationGroup_of_semilinear`: `c` maps `G^{u+}` of
`Ω / K` onto `G^{u+}` of `Ω' / K'`, for every real `u`.

## Proof (as implemented)

**Comparison** (section `Comparison`). If two representations agree on a subgroup `S`, they
have the same `S`-fixed vectors (`fixedVectors_eq_of_eqOn`) and the same kernel of the
projection to the `S`-coinvariants (`coinvariantsKer_eq_of_eqOn`): in both cases the
restrictions to `S` are equal.

**Twists** (section `Twist`). For `v > 0`, `G^v ≤ P`, since `P` is the closure of the
subgroup supremum of the `G^w` with `w > 0`
(`Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup_le_localWildInertia`). For `u ≥ 0`, `G^{u+} ≤ P`, by
monotonicity of the closure: the subgroup supremum defining `G^{u+}` runs over `v > u ≥ 0`
(`upperPlusRamificationGroup_le_localWildInertia`). On the preimage under `f` of a
subgroup of `P` the twist acts as `A`, because there `(χ h) • A h = A h`
(`twist_representation_eq_of_eq_one`). The three cases of `slopeSummand` (`μ = 0` with `P`;
`μ > 0` with `G^{μ+}` and `G^μ`; `μ < 0`, where both are `0`) then follow from the comparison
lemmas. The slope set and the Swan conductor are defined from the summands, so they agree.

**Transport** (section `Transport`). Write `c⁻¹ ∘ f'` for `c.symm.toMonoidHom.comp f'`. For a
subgroup `S` of `Ω ≃ₐ[K] Ω`, the preimage of `S` under `c⁻¹ ∘ f'` is the preimage under `f'`
of the image of `S` by `c` (`Subgroup.comap_comap`, `Subgroup.map_equiv_eq_comap_symm'`). The
module `Langlands.LocalFactor.Ramification.Herbrand.SemilinearTransport` shows that `c` maps
`P`, every `G^μ` and every `G^{μ+}` of `Ω / K` onto the corresponding group of `Ω' / K'`
(`map_localWildInertia_of_semilinear`, `map_localAbsoluteUpperRamificationGroup_of_semilinear`
and `map_closure_iSup_localAbsoluteUpperRamificationGroup_of_semilinear` with the predicate
`(u < ·)`). Rewriting the three preimages in the definition of `slopeSummand` gives the
equality.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
  de Weil*, Publ. Math. IHÉS 65 (1987), (2.1.2.4)–(2.1.2.5), p. 152 (the slope decomposition
  and `s(V)`, defined through the restriction to `P`) and, for the field automorphisms to which
  the transport clause applies, Corollaire (1.2.2.3), p. 143, and (2.5.6), p. 169.
- Jean-Pierre Serre, *Local Fields*, GTM 67 (1979), IV §3, pp. 73–77 (upper numbering).

## Dependencies

The module imports `Langlands.Correspondence.Laumon.SlopeCalculus` and
`Langlands.LocalFactor.Ramification.Herbrand.SemilinearTransport`. It uses no declaration of
weil-conjectures. Its declarations depend only on `propext`, `Classical.choice` and
`Quot.sound`.
