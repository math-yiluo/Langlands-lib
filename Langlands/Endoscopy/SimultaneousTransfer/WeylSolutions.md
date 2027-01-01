# Weyl stability of the elliptic transfer domain

`LocalMatching.Automorphisms.change` takes the normalized transition of
a pair automorphism as a change of stable coordinates. For an element
lifting to a rational normalizer, `rowChange` verifies the comparison on
all strong rows. Alignment and the scalar law come from the lift and the
normalized factor action. The target volume comparison gives the extra
neutral volumes by `regularVolume_match`, including at elements singular
in the ambient group. Thus `solves_iff` intertwines the two actions on
individual solutions even without a total transfer map.

For a representative Levi with `LeviCosets` data `C`, assume
`C.SolutionComparison R` as provided by the normalized transporters of
`NormalizerSolutions`. `domain_iff` characterizes the elliptic transfer
domain on the Levi. A source class belongs to it precisely when, after
undoing the source identification, **every** Weyl translate has a
solution at **each** pair coordinate of the fiber.

Indeed, choose an elliptic label over the specified pair with the desired
coset. The comparison gives a solution for its representative. The
remaining Weyl element comes from a pair automorphism and preserves
solvability by the first result. Conversely, take just the chosen
representatives and apply the inverse stable alignments and the reverse
solution comparisons. Right multiplication of the Weyl variable now
gives `weyl_domain` on the entire domain. With compatible ambient data,
`stableDomain` specializes this to the cuspidal stability condition of
`CuspidalLeviRows`.

This is a domain version of the normalizer and pair automorphism
comparison in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.3.4, pp. 62–63 and I.4.11(i)–I.4.12, pp. 95–97.
The argument requires the indicated transition and coset data. It assumes
neither individual transfer existence nor local constancy of the lower
matching sums.
