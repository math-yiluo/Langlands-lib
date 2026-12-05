# Normalized localizations of subrepresentations

Let `T = (M, U, P)` be a closed semidirect triple in a locally compact
nonarchimedean group `G`, and let `χ` be a character of `U` invariant under
`M` (`ClosedSemidirect.Character`). Its normalized localization functor
`χ.normalizedLocalizationFunctor` (`r_{U,θ}` of Bernstein and Zelevinsky) sends a
smooth representation `A` of `G` to the quotient of `A` by the span of the
vectors `π(u)ξ - θ(u)ξ`, with `M` acting through the inverse square root of the
modulus.

## Contents

- `localizedSubrep χ A S`: for a subrepresentation `S` of `A`, the range of
  `r_{U,θ}` applied to the inclusion `S → A`, a subrepresentation of
  `r_{U,θ}(A)`. `mem_localizedSubrep` identifies it with the set of classes of
  vectors of `S`; `mk_mem_localizedSubrep` is the inclusion of such classes.
- `localizedSubrep_mono` (monotone in `S`) and `localizedSubrep_top`
  (the localization of `A` itself is everything).
- `localizedSubrep_mapIntertwining`: for an intertwiner `f : A → B`, localizing
  the image `f(S)` (`Subrepresentation.mapIntertwining`) gives the image of the
  localization of `S` under `r_{U,θ}(f)`. `localizedSubrep_range` is the case of
  the range of `f`.
- `localizedSubrep_ker_le`: the localization of the kernel of `f` lies in the
  kernel of `r_{U,θ}(f)`.
- `normalizedLocalizationFunctor_map_injective`: if every compact subset of `U`
  is contained in a compact subgroup of `U`
  (`Jacquet.Localization.IsLimitOfCompactSubgroups`), `r_{U,θ}` sends injective
  intertwiners to injective intertwiners.
- `subrepOf A S S'`: `S` viewed inside the representation on `S'`, so that
  `SmoothRep.subquotient A S' (subrepOf A S S')` is the subquotient `S'/(S ∩ S')`.
- `subsingleton_localization_subquotient`: if every compact subset of `U` is
  contained in a compact subgroup of `U`, `S ≤ S'` and the localization of `S'`
  lies in that of `S`, then the localization of the subquotient `S'/S` is zero.

## Proofs

Membership is read off the definition: elements of the localization of `S` are
classes of vectors of `S` (`Jacquet.Localization.mk_surjective`), and the
localized inclusion sends the class of `v` to the class of `v`
(`normalizedLocalizationFunctor_map_mk`). Monotonicity, the image and range
formulas and the kernel inclusion follow from this description.

Injectivity is `Jacquet.Localization.map_injective_of_smooth`: the localized
map is the twist of the plain localized map by the inverse half-modulus, which
does not change the underlying linear map.

For the subquotient, every element of its localization is the class of the
image of some `y ∈ S'`. The class of `y` in the localization of `A` lies in the
localization of `S`, so it equals the class of some `v ∈ S`. Injectivity of the
localized inclusion of `S'` makes the classes of `y` and `v` equal already in
the localization of `S'`, and `v` maps to zero in `S'/S`. Hence the element is
zero.

## Source

I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive
p-adic groups I*, Ann. Sci. ÉNS 10 (1977): §1.8(b), printed page 444 (PDF
page 5), defines the localization, and Proposition 1.9(a), printed page 445
(PDF page 6), gives its exactness when every compact subset of `U` is contained
in a compact subgroup of `U`; exactness is what identifies the localization of a
subrepresentation with a subrepresentation of the localization. Literature ID
`bernstein-zelevinsky-1977-induced-i`.
