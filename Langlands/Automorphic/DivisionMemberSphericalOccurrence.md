# Spherical local occurrences of division-algebra summands

The Lemma of Deligne, Kazhdan and Vignéras, *Représentations des
algèbres centrales simples p-adiques* (1984), B.1.e, printed pp. 80–81,
compares two automorphic representations of `Aˣ` whose components agree
outside a finite set of places. Godement and Jacquet, *Zeta Functions of
Simple Algebras*, LNM 260 (1972), proof of Corollary 13.8, printed
pp. 180–181, use spherical vectors at the split places outside the
exceptional set. In the Library, `IsOutsideComponentsMember` expresses
agreement at a split finite place by equality of spherical Hecke
characters in a prescribed matrix chart. This module turns that
condition into statements about local models of the two summands.

## Statement

Fix a finite place `p` of the number field `F`, an algebra isomorphism
`s : F_p ⊗_F A ≃ M_{r+1}(F_p)` and a character `χ` of the spherical
Hecke algebra of `GL_{r+1}(F_p)`. Here `G` is the unit group scheme
`FiniteAlgebraUnits.groupScheme (Module.finBasis F A)`, and `hG`
states that it is connected reductive.

`DivisionMemberSphericalOccurrenceStatement hG s χ` concerns two closed
irreducible subrepresentations `T` and `T'` of
`L²([G]) = Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)` under
the canonical right action. Both have spherical Hecke character `χ` for
the action `divisionL2LocalAction hG p s` of `GL_{r+1}(F_p)` obtained
through `s` (`HasSphericalHeckeCharacterOn`). It also concerns
admissible irreducible representations `ρ` on `V` and `ρ'` on `W` of the
local points `G(F_p)`, together with nonzero linear maps `j : V → T` and
`j' : W → T'` intertwining them with the right action of the local factor
at `p`. The statement concludes that `ρ` and `ρ'` are equivalent. It
also concludes that for every algebra isomorphism
`t : F_p ⊗_F A ≃ M_{r+1}(F_p)` both models have one-dimensional fixed
spaces under the integral subgroup
`FiniteAlgebraUnits.PlaceChart.integralOpenSubgroup A p r t`, the
preimage of `GL_{r+1}(𝒪_p)` under the chart defined by `t`.

## Proof

`divisionMemberSphericalOccurrence` proves the statement. Transport `ρ`
to `GL_{r+1}(F_p)` through the chart of `s`. The vector of `T` given by
`HasSphericalHeckeCharacterOn` is fixed by `GL_{r+1}(𝒪_p)`. By
`unitaryOccurrenceCoefficients`, a nonzero fixed space in the Hilbert
summand yields a nonzero fixed vector in the occurring smooth model.
Because the occurrence intertwines the spherical corner actions, this
vector is an eigenvector of the spherical Hecke algebra with
character `χ`. The same holds for `ρ'`. Two irreducible admissible
representations with the same corner character are equivalent by
`Hecke.nonempty_equiv_of_cornerAction_eq_zero_iff`, and this equivalence
is transported back to `G(F_p)`.

Commutativity of the spherical Hecke algebra gives a fixed space of
dimension one for the level of `s`
(`Hecke.finrank_fixedVectors_eq_one_of_corner_comm`). For another chart
`t`, `exists_conj_integralOpenSubgroup` shows that the level of `t` is
conjugate to the level of `s` by a local point. `finrank_fixedVectors_conj_eq`
then shows that conjugate subgroups have fixed spaces of equal dimension.
