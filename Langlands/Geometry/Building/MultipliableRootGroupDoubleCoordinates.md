# Valued unitary coordinates that see the doubled root group

Module `Langlands.Geometry.Building.MultipliableRootGroupDoubleCoordinates`, namespace
`Langlands.Geometry.Building`. All declarations are at an arbitrary universe `u`.

## Statements

Let `F` be a nonarchimedean local field, `K = inertiaFixedField F` its maximal unramified
field, `G` an affine group scheme over `Spec K` with building data
`B : MaximalUnramified.BuildingData F G`, and `b` a character of the split torus `B.S`.

- `ValuedUnitaryRootGroupCoordinates.IsDoubleRootCentral P`, for valued unitary coordinates
  `P : ValuedUnitaryRootGroupCoordinates B b` with fields `E = P.base`, `L = P.extension` and
  homomorphism `P.inclusion : R_{E/K} U_{L/E} ⟶ G`: for every rational parameter
  `p = (u, v)` (an element of `SU3Root.rationalParameters E L`), the coordinate point of `p`
  lies in the doubled root group `U_{2b}(K)` (`rootGroupPoints B.i (2 • b)`) if and only if
  `u = 0` (`p.first = 0`). The coordinate point is the image under `P.inclusion` of the
  rational point of the Weil restriction corresponding to `p`, read through
  `SU3Root.unitaryRationalPointsEquiv` and `AffineWeil.sectionsEquiv`; this is the same point
  whose `b`-value the field `P.depth` records.
- `exists_valuedUnitaryRootGroupCoordinates_double B b h2b`: for a relative root `b` with
  `2 • b` again a relative root, there are valued unitary coordinates
  `P : ValuedUnitaryRootGroupCoordinates B b` with `P.IsDoubleRootCentral`.

The record `ValuedUnitaryRootGroupCoordinates` itself contains no condition relating the
coordinates to `U_{2b}`; the second statement adds this condition to the existence theorem
`multipliableRootGroupCoordinatesExistence`.

## Mathematical origin

Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), Construction 2.9.16, display
(2.9.3) (printed p. 117), literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`: for a
multipliable root `a` the isomorphism `R_{E/K} U_{L/E} → U_a` restricts to an isomorphism
`R_{E/K} U⁰_{L/E} → U_{2a}`, where `U⁰_{L/E}` is the subgroup of elements `(0, v)`. Here this
is recorded on rational points, for the coordinates constructed in the Library's existence
proof.

## Proof

The proof follows the proof of `multipliableRootGroupCoordinatesExistence_of_algebraicSU3`
(module `MultipliableRootGroupCoordinatesReduction`), applied to the published theorems
`algebraicSU3RootCoordinatesExistence` and
`Langlands.GroupScheme.RelativeRoot.unitaryChartUpgrade`, and keeps one more fact.

1. As there, one obtains coherent algebraic SU3 coordinates `C` of `b` with Weyl normalization,
   smooth closed representatives `jU : U ⟶ G` of `U_b` and `j₂ : U₂ ⟶ G` of `U_{2b}`, a
   commutator pairing `D`, weight vector coordinates and a Heisenberg normal form, the rational
   chart `φe` (the parametrization `C.positive.equiv` pulled back to `U(K)` along `jU`), and
   from the unitary chart upgrade a homomorphism `ψ : R_{E/K} U_{L/E} ⟶ U` that agrees with `φe`
   on rational points and such that `ψ ≫ jU` represents `U_b`.
2. The extra fact: the point `C.positive.equiv p` lies in `U_{2b}(K)` if and only if
   `p.first = 0`. This is the field `C.positive.double` of the unitary coordinates of `C`
   (whose central parameters are those with first coordinate `0`), together with the
   injectivity of `C.positive.equiv`. The reduction uses the same fact, through
   `D.isFppfQuotient`, to see that `φe` sends exactly these parameters to the kernel of the
   quotient map of `D`.
3. The coordinates are `⟨C.base, C.extension, ψ ≫ jU, _, C.coordinateOrigin Z hZ B.apartment hn, _⟩`
   with the depth field proved as in the reduction (`coordinateOrigin_depths`). Since the
   coordinate point of `p` under `ψ ≫ jU` is `φe p ≫ jU = C.positive.equiv p`, step 2 gives
   `IsDoubleRootCentral`.

The proof is elaborated with `maxHeartbeats 400000`.
