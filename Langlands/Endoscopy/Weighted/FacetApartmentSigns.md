# Signs of roots and dynamic subgroups of cocharacters in a chart apartment

The module `Langlands.Endoscopy.Weighted.FacetApartmentSigns` compares the dynamic subgroups of
two rational cocharacters of a tame chart `C : Chart R P` over a nonarchimedean local field `F`
that lie in the chart's apartment. Here `C.InApartment ψ w`
(`Langlands.Endoscopy.Weighted.FacetRadical`) says that on every geometric point the cocharacter
`ψ : GmF ⟶ C.G` lands, through the chart point, in the pinned torus, where each chart character
`χ` takes the value `u ^ w χ` with `w : D.X →ₗ[ℤ] ℤ`. The comparison reads inclusions of the
dynamic parabolics `P(ψ)` and centralizers `Z(ψ)` off the signs of `w` on the roots of the
subsystem `R`.

This is the standard description of the parabolic subgroups containing a maximal torus by sign
conditions on roots (Borel–Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), §4; the
dynamic method of Conrad, Gabber and Prasad, *Pseudo-reductive Groups*, Chapter 2). The module
deduces it for charts from the Library's form over a field with a maximal split torus,
`relativeRootSignInclusions`, applied over the separable closure `K` of `F` to the chart torus
`Chart.torusIncl` of `Langlands.Endoscopy.Weighted.FacetSplitTorusFactor`.

## Results

In namespace `Langlands.Endoscopy.Weighted.Facet.Chart`, for `hψ : C.InApartment ψ w` and
`hψ' : C.InApartment ψ' w'`:

- `InApartment.torusCocharacter hψ`: a cocharacter of the pinned torus (over `K`) such that
  `InApartment.baseChangeCocharacter_eq` holds:
  `Dynamic.baseChangeCocharacter (algebraBaseMap F K) ψ` equals
  `CommGroupScheme.groupHom hψ.torusCocharacter ≫ C.torusIncl`.
- `InApartment.latticePairing_torusCocharacter`: for every character `χ`,
  `latticePairing _ (C.L.weight χ) hψ.torusCocharacter = w χ`.
- `le_iff_baseChange`: if `W` is represented by a homomorphism `j`, then for every subgroup
  functor `U` of `C.G`, `U ≤ W` holds exactly when it holds after base change to `K`.
- `InApartment.parabolic_le_iff`: `Dynamic.parabolic ψ ≤ Dynamic.parabolic ψ'` iff every
  `a ∈ R` with `0 ≤ w (root a)` has `0 ≤ w' (root a)`.
- `InApartment.parabolic_eq_iff`: the two dynamic parabolics are equal iff, for every `a ∈ R`,
  `0 ≤ w (root a) ↔ 0 ≤ w' (root a)`.
- `InApartment.centralizer_le`: if every `a ∈ R` with `w (root a) = 0` has `w' (root a) = 0`, then
  `Dynamic.centralizer ψ ≤ Dynamic.centralizer ψ'`.
- `InApartment.centralizer_eq`: if, for every `a ∈ R`, `w (root a) = 0 ↔ w' (root a) = 0`, the two
  centralizers are equal.

## Proofs

*The cocharacter of the chart torus.* The base change of `ψ` sends every geometric point into
the embedded chart torus, so it factors through `C.torusIncl` by `Chart.exists_torusFactor`;
call the factor `f`. `torusCocharacter` is the base change of the identity cocharacter of the
multiplicative group followed by `f`. `baseChangeCocharacter_eq` holds by unfolding
`Dynamic.baseChangeCocharacter`. For the pairing, the character `f ≫ C.L.weight χ` of the
base-changed multiplicative group descends to an endomorphism `φ₀` of the multiplicative group over
`F` (`characterLattice.baseChangeEquiv`). By `latticePairing_baseChange`, the pairing of
`C.L.weight χ` with `torusCocharacter` is the integer `gmEndEquiv F φ₀`, the exponent of `φ₀`.
Next take the geometric point `u` of the multiplicative group whose value is the image `c` of a
uniformizer of `F`. The chart point of the factor of `u` is `u ≫ ψ`. The chart point is
injective (`WeightImage.point_injective`), so this factor is the torus point that
`C.InApartment ψ w` attaches to `u`. On it, `C.L.weight χ` takes the value `c ^ w χ` by the
apartment condition and `c ^ gmEndEquiv F φ₀` by `Lie.characterValue_baseChange` and
`Lie.characterValue_comp`. Since `c` has infinite order (`not_isOfFinOrder_uniformizer` of
`Langlands.Endoscopy.Weighted.FacetChartDirection`), the exponents agree.

*Descent.* `le_iff_baseChange` combines `fieldExtension_fpqc`, which says that `Spec K → Spec F`
is fpqc, with `SubgroupFunctor.baseChange_le_range_iff`.

*Parabolics.* The dynamic parabolic of `ψ'` is represented over `F`
(`Dynamic.rationalParabolicModel`), so inclusion can be checked over `K`. There
`Dynamic.parabolic_baseChange` and `baseChangeCocharacter_eq` turn both parabolics into dynamic
parabolics of cocharacters of the maximal split torus `C.torusIncl`
(`Chart.isMaximalSplitTorus_torusIncl`). The base change of `C.G` is connected reductive
(`IsConnectedReductive.baseChange_fieldPoint`). So `relativeRootSignInclusions` says the inclusion
holds iff every root of `C.torusIncl` that is nonnegative on the first cocharacter is nonnegative
on the second. The roots of `C.torusIncl` are the characters `C.L.weight (root a)` with `a ∈ R`
(`Chart.mem_roots_torusIncl`), and their pairings are `w (root a)` and `w' (root a)`.
`parabolic_eq_iff` applies this in both directions.

*Centralizers.* The same reduction with `Dynamic.centralizer_baseChange` and the centralizer
model of `Dynamic.rationalParabolicModel` leaves the statement
`dynamicCentralizer_le_of_root_zero_imp` for the split torus `C.torusIncl`. It uses the
connectedness of dynamic subgroups (`dynamicConnected`) and the smoothness and connectedness of
the base-changed group. `centralizer_eq` applies it in both directions.
