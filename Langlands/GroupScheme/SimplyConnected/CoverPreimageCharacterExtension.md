# Characters of a subgroup that are trivial on its preimage in a central cover

Module `Langlands.GroupScheme.SimplyConnected.CoverPreimageCharacterExtension`,
namespace `Langlands.GroupScheme.CoverPreimage`. It complements
[`CoverPreimageCharacters`](CoverPreimageCharacters.md): that module shows
that every rational character of the preimage `C ×_G M` has a positive
multiple restricted from `M`; this one shows that a rational character of `M`
which is trivial on `C ×_G M` has a positive multiple restricted from `G`.
The declarations are derived from published Library results and introduce no
literature assertion.

Notation, as in `CoverPreimageCharacters`. `π : C ⟶ D`, `d : D ⟶ G`,
`j : M ⟶ G`. The preimage of `M` is
`subgroupIntersection (π ≫ d) j` with second projection
`subgroupIntersectionSnd (π ≫ d) j : C ×_G M ⟶ M`; the derived part is
`subgroupIntersection d j = D ×_G M` with projections `f₁` to `D` and `f₂` to
`M`. `i : Z ⟶ G` is a central homomorphism from a commutative group scheme
and `centralProduct i d : Z × D ⟶ G` its multiplication map with `d`.

## General helpers, over an arbitrary base scheme `S`

- `rationalCharacters_ext_points`: two rational characters are equal when
  they take the same value on every point (the published `hom_ext_points`).
- `characterRestrict_injective_of_epi`: if the underlying morphism of
  `q : H ⟶ Q` is an epimorphism over `S`, then `characterRestrict q` is
  injective (cancel `q` and compare on points).
- `IsCentralFppfCover.epi` (namespace `Langlands.GroupScheme`): the
  underlying morphism of a central fppf cover is an epimorphism over `S`. A
  quasi-compact, flat, surjective morphism of schemes is an epimorphism
  (Mathlib), and `Over.epi_of_epi_left` passes this to `Over S`.

## Characters trivial on the preimage

- `characterRestrict_snd_eq_zero`. Let `π` be a central fppf cover and `j`
  monomorphic. If `χ` restricts to `0` on `C ×_G M`, it restricts to `0` on
  `D ×_G M`. The published `toDerivedPart π d j : C ×_G M ⟶ D ×_G M` is a
  central fppf cover (`isCentralFppfCover_toDerivedPart`), hence an
  epimorphism, and `toDerivedPart` followed by `f₂` is the projection of
  `C ×_G M` to `M` (`toDerivedPart_snd`).
- `exists_characterRestrict_eq_nsmul_of_derivedPart`. Let `d` and `j` be
  monomorphic, `i` central with `centralProduct i d` a central fppf cover, and
  `iM : Z ⟶ M` with `iM ≫ j = i`. If `χ` restricts to `0` on `D ×_G M`, then
  `characterRestrict j ψ = N • χ` for some `N > 0` and some rational character
  `ψ` of `G`. Proof:
  1. Let `N > 0` kill the kernel of `centralProduct i d` (field `exponent`).
     The character `ξ = χ ∘ iM ∘ pr₁` of `Z × D` has `N • ξ` trivial on that
     kernel, so the published `exists_characterRestrict_eq_nsmul_of_fpqc`
     gives `ψ` on `G` with `ψ ∘ centralProduct i d = N • ξ`.
  2. The restricted product `ρ : Z × (D ×_G M) ⟶ M`, `(z, y) ↦ iM(z) f₂(y)`
     (`restrictedProduct`), is a central fppf cover
     (`isCentralFppfCover_restrictedProduct`), so it suffices to compare
     `ψ ∘ j` and `N • χ` after composing with `ρ`, which is done on points.
     For a point `x = (z, y)`, `j(ρ(x)) = i(z) d(f₁(y))` by `iM ≫ j = i` and
     the intersection square `f₁ ≫ d = f₂ ≫ j`; this is the value of
     `centralProduct i d` at `(z, f₁(y))`, so `ψ(j(ρ(x))) = χ(iM(z))^N`. On
     the other side `χ(ρ(x))^N = (χ(iM(z)) χ(f₂(y)))^N = χ(iM(z))^N`,
     because `χ` is trivial on `D ×_G M`.
- `exists_characterRestrict_eq_nsmul_of_preimage`: the composite of the two
  previous results. With `π` a central fppf cover, every rational character
  of `M` that restricts to `0` on `C ×_G M` has a positive multiple
  restricted along `j` from a rational character of `G`.

## Mathematical content

For `G` connected reductive over a field, `D = D(G)` its derived subgroup,
`C ⟶ D` the simply connected cover and `Z` a central torus with
`Z · D(G) = G`, the result is the familiar fact that a character of a
subgroup `M ⊇ Z` which is trivial on `M ∩ D(G)` extends, up to a positive
multiple, to `G`, because `G/D(G)` is a quotient of `Z`
(Borel, *Linear Algebraic Groups*, §14.2, for `G = R(G) · D(G)` with finite
intersection; Milne, *Algebraic Groups* (2017), Proposition 12.46(b), for the
central product as a quotient map). The positive multiple
absorbs the finite kernel `Z ∩ D(G)` of the central product, as in fppf
descent of homomorphisms to `𝔾ₘ`.
