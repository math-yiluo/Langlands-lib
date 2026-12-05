# The image of the adjoint torus in the translations of a quasi-split apartment

Source: Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`:
Remark 6.1.23, printed p. 208 (PDF p. 239), Lemma 6.4.10, printed
pp. 227–228 (PDF pp. 258–259), Fact 6.5.1, printed p. 230 (PDF p. 261),
and Proposition 7.11.4, equivalence of (2) and (3), printed pp. 279–280
(PDF pp. 310–311). The 1 November 2024 corrections,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
leave these items unchanged. Their correction to §2.5(b) (p. 24) fixes
the torus valuation map as `ω_T(t) = (χ ↦ ω(χ(t)))`, the convention of
`IsAdjointTorusTranslation`.

## The statement

`QuasiSplitAdjointTorusLatticeStatement` quantifies over fields `k` and
`K` with `K/k` finite Galois, a group `G` over `k` with affine structure
morphism, and a surjective integer valuation `v` of `k` (`hv`) with
Henselian valuation ring (`hH`), so that `v(k×) = ℤ` as in Chapter 6.
It takes building data
`B : IntegerValuationBuildingData v G`, a Galois-compatible pinning
`P : GaloisCompatiblePinningData k K G` whose torus represents the
centralizer of the maximal split torus `B.S` (`hj`) and is a closed
subgroup of `G` (`hjc`), and a real cocharacter `w : V B.S`. It asserts

`B.IsAdjointTorusTranslation hH P hj w ↔ B.IsRootFieldLatticeTranslation hv hH P hj w`.

Neither predicate mentions `hjc`. The hypothesis holds in the source
setting, where the maximal torus `T` is a closed subgroup of `G`, and
it makes the torus of `P` affine of finite type over `k`, so that its
maximal split subtorus `B.S` is its largest split subtorus.

`IsAdjointTorusTranslation` (in `QuasiSplitAdjointTorusTranslation`)
says that the class of `w` in `V(S_ad)`, the quotient of `V B.S` by the
common kernel of the relative roots, lies in `ω(T_ad(k))`: some family `c` on the simple roots of `P` with values
in `Kˣ`, with `c (σ a) = σ (c a)` for the Galois action, has the value
at `w` of the restriction of each simple root `a` equal to the
valuation of `c a`. `IsRootFieldLatticeTranslation` (in
`QuasiSplitChevalleyPoints`) says that for every nondivisible relative
root `a` and every absolute root `β` of the torus of `P` over `K`
restricting to `a`, the value `a(w)` is an integer multiple of
`henselianValueStep hv hH (rootOrbitField k K P.inclusion β)`, the
positive generator `v_a` of the value group of the field of definition
of `β`.

## Relation to the source

Chapter 6 normalizes the valuation by `ω(k×) = ℤ` (printed p. 195,
PDF p. 226). Lemma 6.4.10 says that `ω(T_ad(k))` consists of the `v`
with `a(v) ∈ e_a⁻¹ ℤ` for all nondivisible relative roots `a`, equivalently
for all simple relative roots, where `e_a` is the ramification index of
the field of definition of a lift of `a`. With `v` normalized so that
its value group is `ℤ`, the value group of that field is `e_a⁻¹ ℤ`,
which is `v_a ℤ` in the notation of Fact 6.5.1. So the statement is
Lemma 6.4.10 for the lattice condition on all nondivisible roots, and
it is the equivalence of conditions (2) and (3) of Proposition 7.11.4.

KP prove the lemma by writing `T_ad` as an induced torus. In the terms
of the two definitions: a Galois orbit of simple roots with stabilizer
fixing the field `k_a` contributes the units of `k_a`, and a value in
`v_a ℤ` is realized by an element of `k_a`, which is then spread over
the orbit by the Galois action. Conversely, for a rational family `c`
and any absolute root `β`, the product of the `c` over the expression of
`β` in simple roots is fixed by the stabilizer of `β`, so it lies in
the field of definition of `β`, and its valuation is `a(w)`.

This module states the proposition and does not prove it.
