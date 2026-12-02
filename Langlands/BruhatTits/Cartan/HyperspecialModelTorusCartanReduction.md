# Reduction of the hyperspecial Cartan decomposition to the centralizer factorization

Module `Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanReduction`.

The main theorem is

```
hyperspecialModelTorusCartan_of_centralizer :
  IntegralModel.HyperspecialModelTorusCentralizerStatement.{u} →
    HyperspecialModelTorusCartanStatement.{u}
```

at an arbitrary universe `u`. The target `HyperspecialModelTorusCartanStatement` is the covering
part of Getz–Hahn, *An Introduction to Automorphic Representations* (2024), Theorem B.5.4. It
is explained in `HyperspecialModelTorusCartanStatement.md`. The hypothesis
`HyperspecialModelTorusCentralizerStatement` has the same hypotheses on `F`, `G`, `M`, `S`
and `j`. It asserts that every point of `G(F)` centralizing `i = M.genericTorusMap S j` is
`k · i(s)` with `k ∈ M.integralPoints` and `s ∈ S(F)`. It is explained in
`Langlands/GroupScheme/IntegralModel/HyperspecialModelTorusCentralizerStatement.md`. This
module proves the implication and does not prove the centralizer statement. The theorem
depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

Throughout, `F` is a nonarchimedean local field, `G` a connected reductive `F`-group, `M` a
model of `G` over `𝒪[F]` with connected reductive special fibre, `K = M.integralPoints`, and
`Z(φ) = centralizerPoints φ` for a torus map `φ` into `G`.

## Relation to the source proof

Getz–Hahn derive Theorem B.5.4 from three ingredients. The first is the Cartan decomposition
for the parahoric group scheme at a hyperspecial point `x`. The second is the choice of `x`
so that the identity of `G` extends to an isomorphism of that scheme with the given model
(Kaletha–Prasad, Proposition 9.9.3). The third is Lemma B.5.3: maximal split tori of the model
are conjugate under its integral points. The Lean proof follows the same route with these
inputs:

- The Cartan decomposition is taken from
  `parahoricCartanConclusions_of_satisfiesGroupAxioms` (corrected Kaletha–Prasad Theorem
  5.2.1). Its middle factor is the image of the centralizer points of the datum's maximal split
  torus, not the cocharacter values `λ(ϖ)`. This is why the centralizer statement is needed.
- In place of an isomorphism of models, the proof uses two facts: `K` is the norm-one
  stabilizer of a special point, and the identity of `G` extends to a homomorphism from the
  full model of that point to `M`.
- Lemma B.5.3 is `IntegralModel.henselianSplitTorusConjugator`.

## Step 1: integral conjugacy of centralizers

`conj_mem_centralizerPoints_of_comm e g h hc` states the following. Let `i ≫ Int(g) =
groupHom e.hom ≫ j` for an isomorphism `e` of commutative group schemes over `F`. Then
`c ∈ Z(i)` implies `g c g⁻¹ ∈ Z(j)`. The proof is `mem_centralizerPoints_transport`,
rewritten with `comp_innerIso_hom` and `constantPoint_self`.

`exists_integralPoint_conj_centralizerPoints` takes two split `𝒪[F]`-tori `S`, `T` with
closed maps `j`, `j₀` into `M` whose generic maps are maximal split tori of `G`. It gives
`k ∈ K` with `k⁻¹ c k ∈ Z(M.genericTorusMap S j)` for every `c ∈ Z(M.genericTorusMap T j₀)`.
The proof applies `IntegralModel.henselianSplitTorusConjugator` (Getz–Hahn Lemma B.5.3). Its
inputs are:

- `𝒪[F]` is henselian (`IntegralModels.henselianLocalRing_integer`);
- `M` is smooth (`IntegralModel.isSmooth_of_reductive_localField`);
- the special fibre of `M` is connected (`IsConnectedReductive.connectedSpace`);
- the residue map is surjective.

The resulting integral point `k = A.genericPoint M` lies in `K`
(`genericPoint_mem_integralPoints`). The square `inverse_generic_comm` says that conjugation
by `k⁻¹` carries the generic fibre of `j₀` to that of `j` up to a torus isomorphism. The
previous lemma then transports the centralizer.

`mem_centralizerPoints_comp e hc` states that a point centralizing `i'` also centralizes
`e ≫ i'` for any homomorphism `e` of tori.

## Step 2: the translated Cartan decomposition

`exists_compactStabilizer_centralizer_compactStabilizer D hD x hx g₀ g` takes building data
`D` satisfying `SatisfiesGroupAxioms` and a special apartment point `x`. Every
`g ∈ G(F)` is then `k₁ · c · k₂` with `k₁, k₂` in `D.base.compactStabilizer (g₀ • apartmentMap
x)` and `c ∈ Z(D.base.i ≫ Int(g₀))`. The proof proceeds as follows:

1. A generic cocharacter `ν` is chosen (`IsSplitTorus.exists_genericCocharacter`). The point
   `x` is a vertex by `AffineRootSystem.isVertex_of_isSpecialPoint`.
2. The first conclusion of `parahoricCartanConclusions_of_satisfiesGroupAxioms` writes
   `g₀⁻¹ g g₀ = p₁ · j(z) · p₂`. Here `p₁, p₂` lie in the parahoric subgroup at `x`, and `j` is
   the point map of the datum's centralizer.
3. The parahoric subgroup lies in the norm-one stabilizer of `apartmentMap x`
   (`parahoricAt_le_compactStabilizer`). Conjugation by `g₀` carries that stabilizer to the one
   of `g₀ • apartmentMap x` (`conj_mem_compactStabilizer`).
4. `j(z) ∈ Z(D.base.i)` because the centralizer datum represents the centralizer
   (`torusCentralizer_carrier_base`). Conjugation by `g₀` carries it into
   `Z(D.base.i ≫ Int(g₀))`.

## Step 3: a special point with stabilizer `K` and a model homomorphism

`exists_special_modelHom_of_descent` takes data `D` with `SatisfiesGroupAxioms` and the
explicit components of unramified descent (`KPBuildingDatum.SatisfiesUnramifiedDescent`). These
components are:

- an upper building `C` over the maximal unramified extension, with a semilinear Galois action
  `Γ`;
- an injective `G(F)`-equivariant map `e` of reduced buildings, whose image is the `Γ`-fixed
  locus;
- a zero datum `E` and the model comparison `HasUnramifiedModelComparison C e E` (UR 4).

From these it produces a special apartment point `x` and `g₀ ∈ G(F)` with
`M.integralPoints = D.base.compactStabilizer (g₀ • apartmentMap x)`, and a homomorphism of
models over `𝟙 G` from the full model of `{g₀ · x}` to `M`. The proof runs as follows:

1. `IntegralModel.specialStabilizerStatement_of_unramified` is applied to
   `IntegralModel.unramifiedSpecialStabilizer` and to
   `unramifiedBuildingDescentStatement_of_apartmentDescent unramifiedApartmentDescent`. This
   gives a special point `y` of `D.base` whose norm-one stabilizer is `K`.
2. `IntegralModel.unramifiedSpecialStabilizer` applied to `C` gives a point `x'` of `C`. The
   image `K^ur` of the integral points of `M` over the maximal unramified extension is the
   norm-one stabilizer of `x'`, and `x'` is the only point that `K^ur` fixes.
3. By `unramifiedIntegralImage_semilinearAction_eq_of_unique_fixed`, `x'` is fixed by `Γ`, so
   `x' = e z` for some `z`. Then `integralPoints_eq_compactStabilizer_of_unramified` gives
   `K = D.base.compactStabilizer z`.
4. A special point is the only point fixed by its norm-one stabilizer
   (`eq_of_compactStabilizer_fixed_of_special_buildingPoint`), so `z = y`. Write
   `y = g₀ • apartmentMap x` with `x` special.
5. Let `Ω = BuildingModelIndex.ofApartment g₀ {x} …`. UR 4 gives a model `N` over the
   unramified integers whose integral points are the norm-one points fixing `e '' Ω`. It also
   gives an isomorphism over the identity between `N.full` and the unramified base change of
   the full model of `Ω`. These points fix `e y = x'`, so they lie in `K^ur`.
6. `IntegralModel.unramifiedSmoothHomExtension` (Kaletha–Prasad Corollary 2.10.10) then
   extends `𝟙 G` to a homomorphism from the full model of `Ω` to `M`. The full model is smooth
   by `full_smooth`.

`exists_datum_special_modelHom hG M hM` supplies the data. `groupAxiomsExistence` gives data
satisfying the group axioms. `unramifiedDescentOfGroupAxioms` replaces them by data that also
satisfy `SatisfiesUnramifiedDescent`, and the previous theorem is applied to the unpacked
components. The helper `isBoundedSubset_singleton` shows that a single apartment point is a
bounded subset.

## Step 4: the integral torus

`exists_integralTorus_of_modelHom M D hD x g₀ φ` starts from the integral torus
`τ = D.models.torus Ω g₀ {x} rfl` of Kaletha–Prasad Axiom 4.1.20(3). This torus has generic
isomorphism `τ.genericIso` to the datum's torus, an inclusion into the neutral model of `Ω`,
and generic inclusion `D.base.i ≫ Int(g₀)`. Define the composite

`j₀ = τ.inclusion ≫ (model Ω).inclusion.hom ≫ φ.hom`.

The three generic compatibility squares give
`M.genericTorusMap τ.torus j₀ = τ.genericIso.hom ≫ D.base.i ≫ Int(g₀)`. From this identity:

- `j₀` has a maximal split generic fibre, by `IsMaximalSplitTorus.comp_iso` and
  `IsMaximalSplitTorus.iso_comp`;
- `τ.torus` is split, by the torus clause `hD.bruhatTitsGroupSchemes.torus_clause`;
- `j₀` is closed, by `IntegralModel.isClosedSubgroup_of_split_generic`;
- every point of `Z(D.base.i ≫ Int(g₀))` centralizes the generic fibre of `j₀`, by
  `mem_centralizerPoints_comp`.

## Step 5: assembly

`hyperspecialModelTorusCartan_of_centralizer` fixes `g ∈ G(F)` and proceeds as follows:

1. Step 3 gives `D`, `x`, `g₀` and `φ` with `K` equal to the norm-one stabilizer of
   `g₀ • apartmentMap x`.
2. Step 4 gives the integral torus `j₀`.
3. Step 1 gives `k₀ ∈ K` with `k₀⁻¹ Z(generic j₀) k₀ ⊆ Z(i)`.
4. Step 2 writes `g = k₁ c k₂` with `k₁, k₂ ∈ K` and `c ∈ Z(D.base.i ≫ Int(g₀)) ⊆ Z(generic j₀)`.
5. The centralizer statement writes `k₀⁻¹ c k₀ = k · i(s)` with `k ∈ K` and `s ∈ S(F)`.

Hence

`g = (k₁ k₀ k) · i(s) · (k₀⁻¹ k₂)`,

and both outer factors lie in `K`.
