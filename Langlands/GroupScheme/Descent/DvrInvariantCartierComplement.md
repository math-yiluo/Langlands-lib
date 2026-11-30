# Invariant Cartier complements over generically separable extensions of DVRs

## Statement

Let `R → R'` be a faithfully flat map of discrete valuation rings whose
fraction-field extension `K → K'` is separable. Let `G` be a group scheme
over `Spec R'` that is smooth, separated and quasi-compact, and let `D`
be a Čech datum on `G` for the cover `Spec R' → Spec R`.
`Datum.exists_invariantCartierComplement` takes an affine open `V` of `G`
that is dense in every fibre and invariant, meaning that its inverse
images under the source and target arrows of the datum's relation
agree. It gives an effective Cartier divisor `Z` on `G` whose support is
the complement of `V`, and whose ideal has the same pullbacks along the
source and target arrows.

## Proof

The divisor is the reduced closed subscheme on the complement of `V`,
that is, the vanishing ideal of this closed set. Every point outside `V`
lies in the closure of a point of the generic fibre outside `V`. This
follows from fibre density together with the affine-complement result
`SmoothDvrPrincipalOpen.exists_generic_generization_not_mem`. So the
complement of `V` is the closure of the generic complement. Since `G` is
smooth over the DVR, its stalks are factorial and `V` is affine and
dense. By the factorial-stalk criterion of `DenseAffineCartierComplement`,
the vanishing ideal of the complement is an effective Cartier ideal.

For invariance, note first that the open generic fibre of `G` is
invariant. The map `Spec R' → Spec R` is surjective, hence injective on
the two points, so related points lie over the same point of `Spec R'`.
Consider the reduced complement of `V` in the open generic fibre. Its
pullbacks along the restricted relation arrows are base changes along
`Spec R' → Spec R` of a reduced scheme over `Spec K`. Hence they are
reduced, by `isReduced_pullback_of_separable_dvrFraction` of
`DvrGenericOpenBaseChange`. They have the same support by invariance of
`V`, so their ideals agree. The vanishing ideal of the whole complement
is the closure ideal of the generic vanishing ideal under the open
immersion of the generic fibre. So the invariance passes to it by
`Datum.ideal_map_open_invariant` of `InvariantSchematicClosure`.

This is the divisor step from Bosch, Lütkebohmert and Raynaud, *Néron Models*
(1990), §6.5, Theorem 1 proof under condition (a), printed p. 160, with the
divisor on the generic fibre constructed using separability of the cover.
