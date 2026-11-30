# Valued unitary coordinates with a Heisenberg normal form

Module `Langlands.Geometry.Building.MultipliableRootGroupHeisenbergCoordinates`, namespace
`Langlands.Geometry.Building`. All declarations are at an arbitrary universe `u`.

## Setting

`F` is a nonarchimedean local field, `K = inertiaFixedField F` its maximal unramified field,
`G` an affine group scheme over `Spec K` with building data
`B : MaximalUnramified.BuildingData F G`, and `b` a character of the split torus `B.S`.
Valued unitary coordinates `P : ValuedUnitaryRootGroupCoordinates B b` (module
`MultipliableRootGroupCoordinates`) have fields `E = P.base`, `L = P.extension` and a
homomorphism `P.inclusion : R_{E/K} U_{L/E} ⟶ G`. The condition `P.IsDoubleRootCentral`
(module `MultipliableRootGroupDoubleCoordinates`) says that the coordinate point of a rational
parameter `(u, v)` lies in `U_{2b}(K)` if and only if `u = 0`.

## Statements

- `ValuedUnitaryHeisenbergCoordinates B b`: a structure consisting of
  - valued unitary coordinates `coords`,
  - group schemes `U`, `U₂` over `K` with homomorphisms `jU : U ⟶ G` and `j₂ : U₂ ⟶ G`
    representing the root subgroups of `b` and of `2 • b` (`hjU`, `hj₂`),
  - a doubled-root commutator pairing `pairing : DoubleRootCommutatorPairing B.i b hjU hj₂`,
    with quotient `V = U / U₂`, and a Heisenberg normal form `normalForm` of it,
  - dimensions `d`, `m` and vector coordinates `e` on `V` and `e'` on `U₂` over every test
    scheme, natural in the test scheme (`he`, `he'`),
  - unitary chart data `chartData : UnitaryChartData K U d m E L` (module
    `RootHeisenbergRetraction`): `K`-linear maps `A : L → K^d` (bijective), `B : L → K^m`, a
    `K`-bilinear map `H : L × L → K^m`, and a homomorphism `ψ : R_{E/K} U_{L/E} ⟶ U`,
  - the equation `comp_eq : ψ ≫ jU = coords.inclusion`.
- `ValuedUnitaryHeisenbergCoordinates.IsChart Q`: the proposition
  `Q.chartData.IsChart Q.normalForm Q.e Q.e'`, that is, `ψ` sends the rational point of every
  parameter `(u, v)` to the chart point `incl(B v + H(u, u)) · sec(A u)` of the normal form.
- `exists_valuedUnitaryHeisenbergCoordinates B b h2b`: for a relative root `b` such that `2 • b`
  is again a relative root, there is `Q : ValuedUnitaryHeisenbergCoordinates B b` with
  `Q.coords.IsDoubleRootCentral` and `Q.IsChart`.

## Mathematical origin

Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), Construction 2.9.16, display
(2.9.3) (printed p. 117), literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`: for a
semisimple simply connected quasi-split group over a field `k` with a Chevalley–Steinberg
system and a relative root `a` of type R2, with lifts `ã`, `ã'` whose sum `b̃` is an absolute
root and with fields of definition `k_ã ⊃ k_b̃ ⊃ k`, there are isomorphisms of `k`-groups
`R_{k_b̃/k} U_{k_ã/k_b̃} → U_a` and `R_{k_b̃/k} U⁰_{k_ã/k_b̃} → U_{2a}`, where `U_{ℓ/k}` is
the unitary root group of KP (2.7.2) and `U⁰_{ℓ/k}` its subgroup of elements `(0, v)`. In
this module the base field is `K`, and `E`, `L` play the roles of `k_b̃`, `k_ã`.

The structure `ValuedUnitaryHeisenbergCoordinates` is internal to the Library and is not taken
from that source. The Library proves the existence of valued unitary coordinates
(`multipliableRootGroupCoordinatesExistence`) by upgrading a parametrization of `U_b(K)` to a
homomorphism of group schemes through a Heisenberg normal form of a representative of `U_b`
(`Langlands.GroupScheme.RelativeRoot.unitaryChartUpgrade`). The record
`ValuedUnitaryRootGroupCoordinates` keeps only the resulting homomorphism and its depths. The
structure of this module keeps the normal form and the chart form `(A, B, H)` as well, so that
morphisms of schemes defined on the normal form, such as the retraction of the module
`RootHeisenbergRetraction`, can be evaluated on coordinate points.

## Proof

`exists_valuedUnitaryHeisenbergCoordinates` repeats the construction in the proof of
`exists_valuedUnitaryRootGroupCoordinates_double` (module
`MultipliableRootGroupDoubleCoordinates`), which follows
`multipliableRootGroupCoordinatesExistence_of_algebraicSU3` (module
`MultipliableRootGroupCoordinatesReduction`), and keeps the intermediate data.

1. The theorem `algebraicSU3RootCoordinatesExistence` gives coherent algebraic SU3
   coordinates `C` of `b` with Weyl normalization. `subgroup_has_smooth_closed_representative`
   gives representatives `jU : U ⟶ G` of `U_b` and `j₂ : U₂ ⟶ G` of `U_{2b}`, and
   `nonempty_doubleRootCommutatorPairing` a commutator pairing `D`. The vector coordinates `e`
   on the quotient come from the weight vector structure of `D`, the vector coordinates `e'`
   on `U₂` from `weightVectorCoordinatesOfNoHigherRoots`, and the normal form `N` is
   `heisenbergNormalForm`.
2. The rational chart `φe` is the parametrization `C.positive.equiv` read in `U(K)` through
   `jU`. By the field `C.positive.double` and the injectivity of `C.positive.equiv`, the point
   `C.positive.equiv p` lies in `U_{2b}(K)` if and only if `p.first = 0`. Through
   `D.isFppfQuotient` this says that `φe p` maps to `1` in the quotient exactly when
   `p.first = 0`.
3. `HeisenbergNormalForm.exists_unitaryChartForm` gives `K`-linear `A`, `B` and `K`-bilinear `H`
   with `A` bijective and `φe (u, v) = incl(B v + H(u, u)) · sec(A u)`. The unitary chart
   upgrade gives a homomorphism `ψ : R_{E/K} U_{L/E} ⟶ U` that agrees with `φe` on rational
   points and such that `ψ ≫ jU` represents `U_b`.
4. The coordinates are
   `P = ⟨C.base, C.extension, ψ ≫ jU, _, C.coordinateOrigin Z hZ B.apartment hn, _⟩`, with the
   depth field given by `coordinateOrigin_depths`. The coordinate point of `p` under `ψ ≫ jU` is
   `φe p ≫ jU = C.positive.equiv p`, so step 2 gives `P.IsDoubleRootCentral`. The chart data
   are `⟨A, B, H, _, ψ⟩`; the equation `comp_eq` holds by definition of `P`, and `IsChart` is
   the rational-point property of `ψ` composed with the chart form of step 3.

The final structure is built in separate `let` and `have` steps. Elaborating it as one structure
literal does not finish in reasonable time, and the chart condition is a separate definition
(`IsChart`) rather than a structure field for the same reason.

The proof is elaborated with `maxHeartbeats 400000`.
