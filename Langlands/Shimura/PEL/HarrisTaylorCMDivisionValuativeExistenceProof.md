# Valuative existence for division-case normalized Harris CM classes

`divisionCMDiscreteValuativeExistence` proves
`DivisionCMDiscreteValuativeExistenceStatement`. For division data `D`, at every small level
`U` and for every structure morphism `Spec V ⟶ Spec F` from a discrete
valuation ring, the restriction from normalized classes over `Spec V` to
normalized classes over the spectrum of its fraction field is surjective.

The proof applies `divisionCMDiscreteValuativeReduction` in
`HarrisTaylorCMDivisionValuativeReduction` to `potentialSemistableReduction`
from `Langlands.AbelianScheme.PotentialSemistableReductionProof` in universe zero,
`abelianReduction` and `neronOggShafarevich`. The
reduction uses division to exclude a toric part from the semistable
reduction, giving potential good reduction. At a place where `U` is small,
the fixed level orbit forces the resulting finite-order Tate monodromy to
act trivially on the corresponding rational Tate module. The
Néron–Ogg–Shafarevich criterion gives an abelian scheme over `Spec V`, and
`cmLevelDiscreteValuativeExistence_of_goodModels` turns this into an
extension of the class with its polarized action, normalized determinant
and dimension conditions, and adelic level orbit up to rational isogeny.

This is the valuative step in the characteristic-zero specialization of
Kottwitz, *Points on some Shimura varieties over finite fields*, §5,
printed pp. 390–392. On p. 392 the division condition on the commuting
endomorphism algebra rules out a toric part in the projectivity argument.
For the left regular module that algebra is the opposite algebra of `A`,
so `D.IsDivision` gives the required condition. The classes in the
conclusion use the normalized CM problem of Harris–Taylor, *The Geometry
and Cohomology of Some Simple Shimura Varieties*, III.1, printed
pp. 89–91.
