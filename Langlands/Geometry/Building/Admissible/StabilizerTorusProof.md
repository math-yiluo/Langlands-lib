# Tori through points with nested stabilizers (KP Lemma 14.8.1)

`Langlands.Geometry.Building.stabilizerTorus` proves
`Langlands.Geometry.Building.StabilizerTorusStatement` in universe `u`. It
applies over every finite extension of the maximal unramified field with the
valuation and building data in the statement.

## Proof

`enlargedStabilizer_eq_oneStabilizer` identifies the enlarged stabilizer
with the norm-one stabilizer of the reduced point. Indeed, the second factor
of the action is a translation, which fixes a coordinate exactly when its
character valuation is zero. The character-kernel points of the reference
split torus fix the reference apartment and lie in the ambient character
kernel, by `map_mem_oneStabilizer_of_splitTorusUnit`. Conjugation by the
source chart element `g` and the stabilizer inclusion therefore send these
points into the norm-one stabilizer of `y.1` in the target.

Write `y.1 = q • B'.apartmentMap z`. The module `PointStabilizerModel` gives a
smooth model of the norm-one stabilizer of `B'.apartmentMap z`. Pulling the
image of the source torus back by conjugation by `q⁻¹` puts its
character-kernel points in this model's integral points. The target reference
torus already has its character-kernel points there. The theorem
`IntegralModel.exists_integral_conj_factor_of_characterKernel` now yields an
integral point `c` whose conjugation factors the pulled-back torus map
through the reference torus via `φ`.

The chart element `h = q * c⁻¹` gives `IsChartTorusMap B B' f g h φ` by
composition with the inverse conjugation. Since `c⁻¹` fixes
`B'.apartmentMap z`, the chart reaches the reduced point `y.1`. Taking the
central coordinate of `y₀` to be `h⁻¹ • y.2` gives
`B'.enlargedTranslatedApartmentMap h y₀ = y`.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
Lemma 14.8.1 and its proof are on pp. 505–506 (PDF pp. 536–537). The
implemented proof uses the integral torus method there. The explicit
conjugator in the norm-one stabilizer realizes the apartment transfer
used in Proposition 9.3.5. The enlarged coordinates use §4.3.

The authors' corrections of 1 November 2024,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
list no change to Chapter 14.
