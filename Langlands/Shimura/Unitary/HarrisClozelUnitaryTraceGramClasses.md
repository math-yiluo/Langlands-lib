# Gram classes of the contributing classes of the unitary trace formula

## Setting

`D : CentralSimpleUnitaryData E F A n` is a CM datum. `E` is a totally real number field and `F` a totally complex quadratic extension of `E`. `A` is an `F`-algebra with the involution `D.involution` of the second kind. `A` is also a `ℚ`-algebra compatibly with `E` and `F`, and the adèles `𝔸_E` of `E` carry a `ℚ`-algebra structure. `G₀ = D.rationalUnitaryGroupScheme` is the rational unitary group. `N₀ = normOneSubgroup ℚ G₀` is its norm-one subgroup of adelic points, and `Γ₀ = rationalNormOneSubgroup ℚ G₀` the principal subgroup, the image of the rational points.

`f` is a complex function on `N₀`, and `r : ContributingTwistedClasses Γ₀ (MonoidHom.id N₀) f` is a family of representatives of the conjugacy classes of `Γ₀` that contribute for `f`: one element of `Γ₀` for each `Γ₀`-conjugacy class of elements `p` with `f(x⁻¹ p x) ≠ 0` for some `x ∈ N₀`. The compact trace formula of `G₀`, `rationalUnitaryCanonicalTraceExpansion` in `HarrisClozelCompactTraceFormulas`, provides such a family for the norm-one average of a test function. The module combines the coordinates of `HarrisClozelUnitaryTraceClasses` with the Gram classes of `HarrisClozelUnitaryGramRegrouping`.

## The representatives in unitary coordinates

These statements assume only that `A` is a ring. Those after the definition that use the contribution condition assume that `D` is a division datum (`hdiv : D.IsDivision`) and that `G₀` is connected reductive (`hG₀`).

- `contributingUnitaryRepresentative D r j` is the unit `g j = rationalNormOneEquiv D (r.representative j)` of `A`, the coordinates of the `j`-th representative. `contributingUnitaryRepresentative_mem_unitary` says that it is unitary.
- `contributingUnitaryRepresentative_distinct`: if `g i` and `g j` are conjugate under the unitary group of `A`, then `i = j`. This is the field `distinct` of `r`, through `isTwistedConjugate_rationalNormOne_iff`.
- `isUnitaryContributing_contributingUnitaryRepresentative`: every `1 ⊗ g j` satisfies `IsUnitaryContributing D hdiv hG₀ f`. This is the field `contributes` of `r`, through `exists_ne_zero_iff_isUnitaryContributing`.
- `exists_isTwistedConjugate_contributingUnitaryRepresentative`: every unitary unit `g'` of `A` such that `1 ⊗ g'` satisfies `IsUnitaryContributing D hdiv hG₀ f` is unitary-conjugate to some `g j`. Let `p` be the element of `Γ₀` with coordinates `g'`. By `exists_ne_zero_iff_isUnitaryContributing`, `p` contributes for `f`, and the field `covers` of `r` gives a representative conjugate to `p` under `Γ₀`. `isTwistedConjugate_rationalNormOne_iff` turns this into unitary conjugacy of the coordinates.

## Gram classes

From here on, `A` is a division ring of finite dimension over `F` with centre `F`. The finiteness and centrality are instance hypotheses; for the datum they hold by `D.finite` and `D.central`. `σ = D.toSecondKindInvolution`.

- `isDivision_of_divisionRing D`: the datum satisfies the division condition `D.IsDivision`, since every nonzero element of a division ring is a unit. The contribution condition below is taken with this proof.
- `exists_isAmbientUnitaryConjugate_contributingUnitaryRepresentative`: every `g j` lies in the ambient conjugacy class of a twisted norm. More precisely, there is a unit `δ` with `IsAmbientUnitaryConjugate σ δ (g j)`, that is, `g j` is unitary and conjugate in `Aˣ` to `D.involution.twistedNorm δ`. Every unitary unit of `A` is itself a twisted norm (`isRationalTwistedNorm_unitary`), so one can take the conjugating unit `1`.

Now fix a unit `δ` such that the twisted norm `a = D.involution.twistedNorm δ` is regular over `F` and unitary (`ha`). Let `C` be its centralizer field and `C₀ = regularNormFixedField σ δ` the fixed field. `rationalGramClass σ δ ha (g j) _` is the adelic Gram class of a representative in the ambient class of `a`, an element of `QuadraticIdeleNormClass C₀ C`, the idèles of `C₀` modulo norms of idèles of `C` (`HarrisClozelUnitaryGramRegrouping`).

- `injective_contributingGramClass`: the representatives `g j` in the ambient class of `a` have pairwise distinct Gram classes. This is `injective_rationalGramClass` applied to `contributingUnitaryRepresentative_distinct`.
- `range_contributingGramClass`: if `C₀` has a real place `w`, the Gram classes of the representatives in the ambient class of `a` form exactly the set of Gram classes `unitaryGramClass σ δ ha x hx` of the adelic unitary conjugates `x⁻¹ (1 ⊗ a) x`, for units `x` of `𝔸_E ⊗_E A`, that satisfy `IsUnitaryContributing`. This is `range_rationalGramClass` with the condition `P = IsUnitaryContributing D _ hG₀ f`. The three hypotheses there are `IsUnitaryContributing.of_isTwistedConjugate`, `isUnitaryContributing_contributingUnitaryRepresentative` and `exists_isTwistedConjugate_contributingUnitaryRepresentative`.
- `card_contributingGramClass`: if `C₀` has a real place, the number of representatives in the ambient class of `a` equals the number of elements (`Set.ncard`) of that set of Gram classes. It combines the two previous statements with `Set.ncard_range_of_injective`. The set is finite, since `r` is a finite family, but the statement does not need this.

Not every idèle class of `QuadraticIdeleNormClass C₀ C` is a Gram class of an adelic unitary conjugate of `a`, so the set on the right is in general a proper subset of that group.

## Origin

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publications mathématiques de l'IHÉS 73 (1991), §4.2, (4.3)–(4.5), printed pp. 121–122, writes the elliptic part of the trace formula of the unitary group as a sum over rational conjugacy classes and regroups the regular terms into stable classes. This module treats the class representatives of the Library's compact trace formula for `G₀`, with the contribution condition of a test function. It groups them by conjugacy classes of `Aˣ` that contain a regular unitary twisted norm, and reindexes the representatives in one such class by adelic Gram classes. It does not formalize the identification of stable conjugacy with conjugacy under `Aˣ`, and it contains no measures, volumes or orbital integrals.
