# Satake parameters of an unramified cuspidal summand of `GL_m`

Module `Langlands.Global.GeneralLinearCuspidalSatakeExistenceStatement`, namespace
`Langlands.Global.ClassicalMatrixModel`.

## Mathematical content

Let `K` be a number field, `v` a finite place and `P` an irreducible summand of the cuspidal
spectrum of `GL_m` over `K`, a cuspidal automorphic representation, with a nonzero vector fixed
by the maximal compact subgroup `GL_m(𝒪_v)` of `GL_m(K_v)`. Then the spherical Hecke algebra of
`GL_m(K_v)` acts on the `GL_m(𝒪_v)`-fixed vectors of `P` by a character, and this character is
the Satake character of some `s ∈ (ℂˣ)^m`. The module states this without proof. It is the step
that gives Satake parameters at the places `v ≠ u` to globalizations that only assert fixed
vectors, such as the outputs of the statement
`GeneralLinearSupercuspidalUnramifiedGlobalizationStatement` of Arthur's Lemma 2.3.3 (module
`Langlands.TraceFormula.GeneralLinearSupercuspidalUnramifiedGlobalizationStatement`); the Satake
parameters enter the local normalizing factors of
`Langlands.Global.SplitBCPartialNormalizationStatement`.

## Statement: `GeneralLinearCuspidalSatakeExistenceStatement`

For every number field `K`, `m`, data `D : GeneralLinearCuspidalData K m`, submodule `P` of the
cuspidal spectrum `D.space` and finite place `v`: if `P` is an irreducible summand and contains
a nonzero vector fixed by `D.action (placeInclusion v g)` for all `g ∈ GL_m(𝒪_v)`
(`FiniteAdelicGL.localIntegral K m v`), then there is `s ∈ (ℂˣ)^m` such that `P` has spherical
Hecke eigencharacter `generalLinearSatakeCharacter v s` for `GL_m(𝒪_v)` and the upper
triangular Borel subgroup.

This is the Satake isomorphism combined with the factorization of irreducible unitary
representations of `GL_m(𝔸_K) = GL_m(K_v) × GL_m(𝔸_K^v)`: the `GL_m(𝒪_v)`-fixed vectors of `P`
are the completed tensor product of the line of `GL_m(𝒪_v)`-fixed vectors of the component
`π_v` with the representation away from `v`, so the spherical Hecke algebra of `GL_m(K_v)` acts
on them by a character, and every character of this algebra is the Satake character of some
`s` (the Satake isomorphism). The function `Φ` of `HasSphericalEigencharacter` is well defined because the Satake
character is trivial on the diagonal units.

The objects are those of the module `Langlands.Global.SplitBCGenericParameter`:
`GeneralLinearCuspidalData` (the group data of the Library's cuspidal spectrum
`fullAEL2CuspidalSubmodule` of `GL_m` with its right action), `IsIrreducibleSummand`,
`GeneralLinearCuspidalData.placeInclusion` (insertion of `GL_m(K_v)` at the place `v`) and
`generalLinearSatakeCharacter v s`, the character
`b ↦ ∏_i (s_i q_v^{-ρ_i})^{ord_v b_{ii}}`, `ρ_i = (m - 1 - 2i)/2`, of the upper triangular Borel
subgroup (`χ_s δ_B^{1/2}`); and `HasSphericalEigencharacter` of the module
`Langlands.Global.SphericalHeckeEigencharacter`: a nonzero fixed vector exists, and some
`Φ : GL_m(K_v) → ℂ` with `Φ(b k) = θ(b)` makes every fixed vector `x` satisfy
`∑_{h K ⊆ K g K} h·x = (∑_{h K ⊆ K g K} Φ(h)) x` for all `g`.

## Sources

The Satake isomorphism for the spherical Hecke algebra of `GL_m(K_v)` and the factorization of
irreducible admissible representations of `GL_m(𝔸_K)` into local components (Flath's tensor
product theorem). The statement is used, without being stated there, in §2.3 of J. Arthur,
*The endoscopic classification of representations: orthogonal and symplectic groups*, AMS
Colloquium Publications 61 (2013), pp. 85–86, where the local normalizing factors at the
unramified places are those of the Satake parameters of the cuspidal representations of Lemma
2.3.3.
