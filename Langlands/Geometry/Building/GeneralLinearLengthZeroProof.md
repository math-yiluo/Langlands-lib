# The length-zero part of the Iwahori–Weyl group of `GL_N`: proof

Module `Langlands.Geometry.Building.GeneralLinearLengthZeroProof`. The theorem
`Langlands.Geometry.Building.generalLinearLengthZero : GeneralLinearLengthZeroStatement` proves
the statement of the module `Langlands.Geometry.Building.GeneralLinearLengthZeroStatement`.
The helper lemmas are in the namespace `Langlands.Geometry.Building.GeneralLinearParahoric`.

Take a nonarchimedean local field `F`, `N ≥ 1`, and `D : KPBuildingDatum` of `G = GL_N` over
`F` satisfying `D.SatisfiesGroupAxioms`, with `P = D.base`. The theorem says:

1. `Z(F)^0` is normal in `N(F)`, `G(F)^0` is normal in `G(F)`, and `g ↦ ord_F(det g)` induces
   `G(F)/G(F)^0 ≅ ℤ`.
2. For every chamber `C` of the apartment, the stabilizer `Ω_C = chamberStabilizer C` of `C` in
   the Iwahori–Weyl group is isomorphic to `ℤ`, and `toComponents` maps it bijectively onto
   `G(F)/G(F)^0`.
3. For `N ≥ 2`, every `n ∈ N(F)` stabilizing `C` whose class generates `Ω_C` permutes the `N`
   vertices of `C` as a cycle of length `N`.
4. The pointwise fixer of the image of `C` in the reduced building is `Z(G(F)) ⊔ P_C`, the
   product of the scalar matrices `F^×` and the Iwahori subgroup `P_C = P.parahoric C`.
5. For `N ≥ 2` this fixer is strictly smaller than the setwise stabilizer of that image.

This is Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, Cambridge University Press, 2023
(literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`), Theorem 7.8.1(1) and 7.8.2 in
the case of `GL_N`, with the description of 15.1.24 and 15.1.33.

## Helper lemmas

- `cycle_of_eq_iff_dvd`: if `f : ℤ → X` satisfies `f a = f b ↔ N ∣ a − b`, `N > 0` and
  `d = ±1`, then `k ↦ f (d k)` is injective on `{0, …, N − 1}`, has the same range as `f`, and
  `f (d N) = f 0`. For surjectivity, `f a = f (d · ((d a) mod N))` because `d² = 1`.
- `exists_eq_scalarPoint_of_mem_center`: a central rational point of `GL_N` is a scalar
  `scalarPoint u`, `u ∈ Fˣ`. Its matrix is central in `GL_N(F)`, hence scalar by
  `Matrix.GeneralLinearGroup.center_eq_range_scalar`.
- `normalizer_smul_image_apartmentMap`: for `n ∈ N(F)` and a set `S` of points of the
  apartment, `n · apartmentMap(S) = apartmentMap(n • S)` in the reduced building
  (`normalizer_smul_apartmentMap`).
- `detOrder_scalarPoint`: `ord(det(u · 1)) = N · ord(u)`.

## Proof of the theorem

The apartment axioms `hA` come from `hD.affineRootSystem.apartmentAxioms`. The normalities in
part 1 are those of `iwahoriWeylExactSequence`. The isomorphism is
`zeroSubgroupQuotientEquiv D hD hN` of the module
`Langlands.Geometry.Building.DepthZero.GeneralLinear.DeterminantOrder`, which sends the class
of `g` to `detOrder F N g = ord(det g)` by definition. That module also gives
`ker_detOrder : (detOrder F N).ker = D.base.zeroSubgroup`, used below as
`g ∈ G(F)^0 ↔ detOrder F N g = 1`.

Fix a chamber `C`. `iwahoriWeylChamberSplitting` gives the bijectivity of
`toComponents` on `Ω_C` (part 2, second half). Composing this bijection with
`zeroSubgroupQuotientEquiv` gives `Ω_C ≃* ℤ` (part 2, first half).
`exists_isChamberRotation_of_isChamber` (module
`Langlands.Geometry.Building.DepthZero.GeneralLinear.LengthZeroTransport`) gives `τ ∈ N(F)`, a
vertex `x₀` and a point `y` with `IsChamberRotation D.base C τ x₀ y`: `τ` stabilizes `C`,
`ord(det τ) = 1`, `τ^a x₀ = τ^b x₀ ↔ N ∣ a − b`, the vertices of `C` are the `τ^a x₀`, `y ∈ C`,
and `τ y ≠ y` for `N ≥ 2`.

**Part 3.** Let `n` stabilize `C` with class generating `Ω_C`. The class of `τ` lies in `Ω_C`,
so it is the `k`-th power of the class of `n` for some `k ∈ ℤ`. Applying
`zeroSubgroupQuotientEquiv ∘ toComponents` gives `k d = 1` for `d = ord(det n)`, so `d = ±1`.
The element `τ^{−d} n` stabilizes `C` and has `ord(det) = 0`, so its class is in the kernel of
the bijection `toComponents` on `Ω_C`. Hence its class is trivial, i.e. `τ^{−d} n ∈ Z(F)^0`. By
`ParahoricBuildingData.smul_eq_smul_of_mk_eq` (module
`Langlands.Geometry.Building.ChamberFixerLemmas`), `n` and `τ^d` act in the same way on the
apartment. By induction, `n^j` acts as `τ^{dj}`. `cycle_of_eq_iff_dvd` for `a ↦ τ^a x₀` gives
the three conclusions with the vertex `x₀`.

**Part 4, `≤`.** Let `g` fix the image of `C` pointwise and put `d = ord(det g)`. Then
`h = τ^{−d} g` has `ord(det h) = 0`, so `h ∈ G(F)^0`, and `h` stabilizes the image of `C`
because `τ` does (`normalizer_smul_image_apartmentMap`). So `h` lies in the zero stabilizer of
the image of `C`. That is the zero fixer of the corresponding facet of the reduced building
(`BruhatTits.MaximalProP.zeroStabilizer_eq_chamberFacetZeroFixer`), so `h` fixes the image of
`C` pointwise, and therefore so does `τ^{−d} = h g⁻¹`. By
`ParahoricBuildingData.normalizer_mem_pointwiseFixer_iff`, `τ^{−d}` fixes `C` in the
apartment, hence fixes its vertex `x₀` (`ParahoricBuildingData.smul_eq_self_of_isFaceOf`).
The period of `x₀` then gives `N ∣ d`, say `d = N q`. Let `s` be the scalar matrix
`(det τ)^q · 1`. Then `ord(det s) = N q = d` (`detOrder_scalarPoint`). So `s⁻¹ g` lies in
`G(F)^0` and fixes the image of `C` pointwise, because `s` fixes every point of the reduced
building (`scalarPoint_mem_fixer`). Thus `s⁻¹ g` is in the zero fixer of `C`, which lies in
`P_C` by `SatisfiesRootGroupActionAxiom.zeroFixer_le_parahoric`. That lemma needs `C` nonempty
and bounded (`BruhatTits.IntegralModels.isBoundedSubset_of_isFacet_of_satisfiesApartmentAxioms`).
Since `s` is central, `g = s (s⁻¹ g) ∈ Z(G(F)) ⊔ P_C`.

**Part 4, `≥`.** Central elements are scalars (`exists_eq_scalarPoint_of_mem_center`), which
fix every point (`scalarPoint_mem_fixer`). `P_C` fixes the image of `C` pointwise
(`ParahoricBuildingData.parahoric_le_pointwiseFixer`).

**Part 5.** A pointwise fixer is contained in the setwise stabilizer. The element `τ`
stabilizes the image of `C`, but it does not fix it pointwise: otherwise `τ` would fix `y ∈ C`
in the apartment (`ParahoricBuildingData.normalizer_mem_pointwiseFixer_iff`), contradicting
`τ y ≠ y` for `N ≥ 2`. The strict inclusion is `IsConcreteLE.lt_iff_le_and_exists`.
