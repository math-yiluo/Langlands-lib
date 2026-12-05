# Chevalley points are the adjoint-torus translates of a Chevalley point

Source: Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`:
Lemma 2.9.14, printed pp. 116–117 (PDF pp. 147–148), Construction
6.1.17, printed pp. 205–206 (PDF pp. 236–237), Proposition 6.1.22 and
Lemma 6.1.26(1), printed pp. 208–209 (PDF pp. 239–240), and Proposition
7.11.4, equivalence of (3) and (4), printed pp. 279–280 (PDF
pp. 310–311). The 1 November 2024 corrections,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
replace the first two sentences of the third paragraph of §6.1(c)
(p. 32), so that the apartment is built from valuations of the root
datum of the adjoint group. This is why the translations come from
`T_ad(k)`. They also correct the definition of the torus valuation map
in §2.5(b) (p. 24) to `ω_T(t) = (χ ↦ ω(χ(t)))`.

## The statement

`QuasiSplitChevalleyTranslationStatement` quantifies over fields `k`
and `K` with `K/k` finite Galois, a group `G` over `k` with affine
structure morphism, and a surjective integer valuation `v` of `k` (`hv`)
with Henselian valuation ring (`hH`). It takes building data
`B : IntegerValuationBuildingData v G`, a Galois-compatible pinning
`P : GaloisCompatiblePinningData k K G` whose torus is a closed subgroup
(`hjc`) representing the centralizer of the maximal split torus `B.S`
(`hj`), and a real cocharacter `w : V B.S`.

Let `o` be the unadjusted Chevalley point
`B.chevalleyPoint hv hH P hj hjc` of `QuasiSplitChevalleyApartment`, and
let `x = (rootAnnihilator B.i).mkQ w +ᵥ o` be its translate by the class
of `w` in the translation space of the apartment. The statement asserts

`B.IsChevalleyPoint hv hH x ↔ B.IsAdjointTorusTranslation hH P hj w`.

`IsChevalleyPoint` (in `QuasiSplitChevalleyPoints`) says that `x` is
the unadjusted Chevalley point of some Galois-compatible pinning, over
some finite Galois extension of `k` in the same universe, whose torus
represents the centralizer of `B.S`. That pinning may have another
splitting field and another Borel subgroup than `P`.
`IsAdjointTorusTranslation` (in `QuasiSplitAdjointTorusTranslation`)
says that the class of `w` in `V(S_ad)`, the quotient of `V B.S` by
the common kernel of the relative roots, lies in the image `ω(T_ad(k))`
of the rational points of the adjoint torus. It is expressed through a
Galois-equivariant family `c` on the simple roots of `P` with values in
`Kˣ`, the values of the relative roots at `w` being the valuations of
the `c a`. This is the formula `a(ω(t)) = ω(a(t))` of the torus
valuation map as corrected in §2.5(b) (corrections, p. 24).

## Relation to the source

Proposition 6.1.22 says: if `φ` is a Chevalley valuation, a valuation
`φ'` is a Chevalley valuation exactly when `φ' = φ + v` for some
`v ∈ ω(T_ad(k))`. The point `o` is the Chevalley valuation of `P` (by
Construction 6.1.17), and every point of the apartment is `o + v` for
some `v`. So the statement is Proposition 6.1.22 with `φ = o`. KP call
a valuation a Chevalley valuation when it comes from a weak
Chevalley–Steinberg system, and by Lemma 2.9.14 and the proof of
Proposition 6.1.22 these are the valuations of `k`-pinnings with torus
`T`. This is how `IsChevalleyPoint` is defined.

The proof in KP compares two pinnings with the same Borel subgroup: the
simple-root vectors differ by an element `t ∈ T_ad(k)`, and the two
Chevalley valuations differ by `-ω(t)` (Lemma 6.1.26(1)). Since
`ω(t⁻¹) = -ω(t)`, the set of these displacements is the image
`ω(T_ad(k))` itself. The equivalence of conditions (3) and (4) of Proposition 7.11.4 is this
statement.

This module states the proposition and does not prove it. The
computation of `ω(T_ad(k))` is the separate Lemma 6.4.10 of the source.
