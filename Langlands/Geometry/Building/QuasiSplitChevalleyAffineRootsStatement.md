# Affine roots of type R1 and specialness at a quasi-split Chevalley point

Source: Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`:
Lemma 2.9.14 and Construction 2.9.16, printed pp. 116–117 (PDF pp.
147–148), Construction 6.1.17, printed pp. 205–206 (PDF pp. 236–237),
Construction 6.1.21, printed pp. 207–208 (PDF pp. 238–239), Definition
6.3.4, Proposition 6.4.11, printed p. 228 (PDF p. 259), and Fact 6.5.1(1),
printed p. 230 (PDF p. 261). The 1 November 2024 corrections,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
leave these items unchanged.

`QuasiSplitChevalleyAffineRootsStatement` quantifies over fields `k`
and `K` with `K/k` finite Galois, a group `G` over `k` with affine
structure morphism, and a surjective integer valuation `v` of `k` (`hv`)
with Henselian valuation ring (`hH`). It takes building data
`B : IntegerValuationBuildingData v G` and a Galois-compatible pinning
`P : GaloisCompatiblePinningData k K G` whose torus is a closed subgroup
(`hjc`) representing the centralizer of the maximal split torus `B.S`
(`hj`). Let `o` be the unadjusted Chevalley point
`B.chevalleyPoint hv hH P hj hjc` of `QuasiSplitChevalleyApartment`. The
statement asserts two things.

1. Let `a` be a relative root of type R1: `2 • a` is not a relative root
   and no relative root `c` has `2 • c = a`. Let `β` be an actual
   absolute root of the torus of `P` over `K` that restricts to `a`, that
   is,
   `s_K ≫ β = characterLattice.baseChange (algebraBaseMap k K) B.S a`
   for the factor `s = torusCentralizerFactor B.i hj`. Then an affine
   functional `ψ` on `B.Apartment` with derivative `rootForm B.i a` lies
   in `B.affineRoots` exactly when `ψ o` is an integer multiple of
   `henselianValueStep hv hH (rootOrbitField k K P.inclusion β)`. This is
   the positive generator `v_a` of the value group of the field of
   definition of `β`, for the prolongation of `v`.
2. `o` is a special point of the affine root system `B.affineRoots`, in
   the sense of `AffineRootSystem.IsSpecialPoint` (KP Definition 1.3.39).

The first part is Fact 6.5.1(1) at the Chevalley valuation. By
Constructions 6.1.17 and 2.9.16 the root group `U_a(k)` is identified
with the root field `k_β`, and the Chevalley valuation of `U_a(k)` is
the valuation of this coordinate. Its values on `U_a(k) - {1}` form the
value group `v_a ℤ`. For a root of type R1 the group `U_{2a}(k)` is
trivial, so the affine roots of Definition 6.3.4 with derivative `a` are
the functionals whose level at `o` is such a value. The second part is
the last assertion of Proposition 6.4.11 for a Chevalley valuation.

`B.affineRoots` is the affine root system `Ψ` of Definition 6.3.4, built
from the root-datum valuations of the apartment. In
`QuasiSplitChevalleyApartment` the value of `o` is the restriction,
first along the centralizer torus and then to rational points, of the
Galois-fixed split Chevalley valuation of the pinning over `K`. This is
the relation of Construction 6.1.21 between the two Chevalley
valuations. Comparing these values with the root-field coordinates of
Construction 2.9.16 uses the Θ-invariance of the root vectors of a
Chevalley–Steinberg system (Lemma 2.9.14).

This module states the proposition and does not prove it. The split
analogue is `SplitChevalleyAffineRootsStatement`.
