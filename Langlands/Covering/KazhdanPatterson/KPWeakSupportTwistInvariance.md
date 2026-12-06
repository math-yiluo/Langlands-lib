# Weak cuspidal supports of weakly equivalent representations

Module `Langlands.Covering.KazhdanPatterson.KPWeakSupportTwistInvariance`.

## Statement

Kaplan, Lapid and Zou (§5.4, p. 1071) define the weak cuspidal support
\(\mathrm{WCusp}(\pi)=[\rho_1]+\cdots+[\rho_k]\) of an irreducible genuine \(\pi\) as a
multiset of weak equivalence classes, that is, of \(X_n(F^\times)\)-orbits of irreducible
genuine representations of the block covers. They state there that \(\mathrm{WCusp}(\pi)\)
depends only on the weak equivalence class of \(\pi\), and accordingly also write
\(\mathrm{WCusp}([\pi])\). The reason is that twisting \(\pi\) by a character
\(\chi\circ\det\) with \(\chi^n=1\) twists a cuspidal pair of \(\pi\) and leaves the weak
classes of its blocks unchanged. This module proves that statement for the Library's
predicate `IsKPWeakCuspidalSupport` (module `KPWeakCuspidalSupport`).

`IsKPWeakCuspidalSupport.of_isKPWeaklyEquivalent`: let `π` and `π'` be genuine smooth
representations of the cover \(G_s\) of \(\mathrm{GL}_s(F)\) in the Kazhdan–Patterson family
(`𝒢 s`, the pointwise product of `K s` with `determinantTwist H c`, with local splitting
data `D s`). If `π` and `π'` are weakly equivalent (`IsKPWeaklyEquivalent`, a twist
\(\pi\chi\cong\pi'\) by `χ : Fˣ →* ℂˣ` with `χ x ^ n = 1`) and
`IsKPWeakCuspidalSupport hn hA K H c D ε π S`, then
`IsKPWeakCuspidalSupport hn hA K H c D ε π' S`.

No irreducibility of `π` or `π'` is assumed, since the predicate does not assume it.

## Proof

Unfold the weak equivalence to `χ`, `hχ` and an isomorphism `e : π χ ≅ π'`, and the
support to a block shape `C`, the map of extensions `m`, a central character `ω`, the
irreducible block representations `ρs i`, a genuine Levi representation `ρ` that is their
metaplectic tensor product at `ω` and is quasicuspidal, and an injective intertwiner
`f : π → Ind ρ`, with `S` the multiset of the classes of the `ρs i`.

1. Every `ρs i` is quasicuspidal on its block cover
   (`isKPQuasicuspidal_factor_of_kpMetaplecticTensor`).
2. `kpDeterminantTwist_induced_product` (module `KPMultisegmentDeterminantTwist`), applied
   to `Ind ρ` itself, gives a genuine Levi representation `τ'` that is a metaplectic tensor
   product of the same `ρs i` at the twisted central character, and an isomorphism
   `e' : (Ind ρ) χ ≅ Ind τ'`.
3. `τ'` is quasicuspidal on the covered Levi, since its blocks are
   (`isKPLeviQuasicuspidal_of_isGenuineMetaplecticTensorProduct`, module
   `KPQuasicuspidalWeakSupport`).
4. The intertwiner `π' → Ind τ'` is the composite of `e⁻¹`, the twist of `f` (the functor
   `kpDeterminantTwist` applied to `f`) and `e'`. Its underlying linear map is the
   composite of the bijections underlying `e⁻¹` and `e'` with the map underlying `f`, since
   the twist does not change underlying linear maps; so it is injective.

The witness for `π'` uses the same `C`, `m`, `ρs` and hence the same multiset `S`.

## Source

Kaplan, Lapid, Zou, *Classification of irreducible representations of metaplectic covers of
the general linear group over a non-archimedean local field*, Represent. Theory 27 (2023),
§5.4 (definition of \(\mathrm{WCusp}\) after Proposition 5.6).
