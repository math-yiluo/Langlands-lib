# Geometric-character groups on the unramified reduced building

The imports in `Langlands.Geometry.Building` are `KPCharacterMoyPrasad`,
`KPUnramifiedLiftParahoricDescent` and `BruhatTitsCompletionCertificateStatement`.

Let `K` be the maximal unramified extension of the nonarchimedean local field
`F`. For affine group-scheme data `B` of type
`MaximalUnramified.BuildingData F H` with torus centralizer `hT` over `K`,
`MaximalUnramified.BuildingData.reducedMoyPrasad B hT y r` extends the
apartment subgroup `B.moyPrasad hT x r` by conjugation. For a presentation
`y = g • B.apartmentMap x`, the value is the conjugate by `g` of that subgroup.
The definition chooses one presentation. `reducedMoyPrasad_smul_apartmentMap`
proves the formula for every presentation. If the chosen one uses `k` and
`x'`, then `k⁻¹g` carries the image of `x` to that of `x'`. Clause 2 of
`MaximalUnramified.localMoyPrasadGroupProperties` transports the apartment
group by `k⁻¹g`. Conjugating by `k` now gives the formula. The lemmas
`reducedMoyPrasad_apartmentMap`, `reducedMoyPrasad_smul` and
`reducedMoyPrasad_antitone` give restriction, equivariance and monotonicity
in the decreasing direction.

`Langlands.Geometry.Building.ConstructedCharacterMoyPrasadStatement` asks
for a single valid `KPBuildingAssignment` satisfying the unramified descent
conclusion of `BruhatTitsCompletionCertificateStatement` for **every**
connected reductive `G` over such an `F` in the given universe. For its
assigned datum `D` write `P = D.base`. The apartment axioms are obtained
from validity. The proposition includes existence of a special comparison
torus and compatible lift. For every such `L`, every `y` in `P.ReducedBuilding`
and every nonnegative depth `r`, let `U(r)` denote the upstairs group just
defined at `L.buildingMap y`. This map is the actual embedding with
`g • [x] ↦ ι(g) • [L.e x]`, where `ι = rationalExtend F K G`.
The two assertions are

* `ι⁻¹(U(r)) = P.characterMoyPrasad hP y r`,
* `ι⁻¹(⨆ s > r, U(s)) = P.characterMoyPrasadPlus hP y r`.

Both suprema defining strict depth are directed unions by antitonicity.
The assignment is quantified existentially and the lifts universally. The
statement uses no supplied filtration on the rational centralizer. This
module proves the upstairs formulas and states the comparison.

The mathematical origin is Moy–Prasad, *Jacquet functors and unrefined
minimal K-types*, §§3.1–3.2, pp. 102–103 (`moy-prasad-1996-jacquet`), in the
normalized base-field scale of `KPCharacterMoyPrasad.md`. The group uses
the connected torus parahoric, its positive-depth geometric-character
congruences and the constant-depth root groups. Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach*, §7.2, Definition 7.3.3, §9.8 and
§13.2, especially Proposition 13.2.5(1)–(2), pp. 468–469
(`kaletha-prasad-2023-bruhat-tits-new-approach`), motivate the root formulation,
descent and conjugation laws. As in the §9.8 correction on p. 41
(`kaletha-prasad-2024-corrections`), no global Levi projection is used.
