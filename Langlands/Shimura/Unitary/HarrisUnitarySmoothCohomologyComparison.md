# Group cohomology of cocompact discrete subgroups of the norm-one Harris group

`harrisUnitarySmoothGroupCohomology` proves the Library statement
`Langlands.Shimura.HarrisUnitarySmoothGroupCohomologyStatement`. Let \(n>1\), let \(\Delta\) be
a discrete subgroup of the norm-one group \(G\) with compact left quotient, and take the Lie
action `harrisUnitarySmoothLieAction Δ` of the complexified Lie algebra on smooth functions
on \(\Delta\backslash G\). This action is the differential of
`harrisUnitarySmoothRightAction`
(`isHarrisUnitarySmoothQuotientDifferential_harrisUnitarySmoothLieAction`). Then for every
finite-dimensional representation \(\rho\) of \(G\) with differential \(\xi\) and every degree
\(i\), the group cohomology \(H^i(\Delta;\rho|_\Delta)\) is isomorphic to the relative
cohomology `HarishChandraPair.tensorCohomology` of the stabilizer pair
`harrisUnitaryStabilizerPair` with coefficients in
\(C^\infty(\Delta\backslash G)\otimes W\). This is Borel–Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, second edition, VII.2.7,
printed p. 142, for the norm-one group acting on its negative-line ball.

## Group cohomology and invariant forms

Choose a basis of \(W\) and let \(e:W\simeq F\) be the coordinate isomorphism to a normed space.
`harrisTransportedRep` transports \(\rho|_\Delta\) to \(F\). Its group cohomology is that of
\(\rho|_\Delta\) (`harrisTransportedRepIso`, `harrisTransportedCohomologyEquiv`). The ball
`harrisNegativeBallSet` is open and convex and contains the origin. The group acts on it by
maps smooth on the ball (`contDiffOn_harrisBallMap_subgroup`). Since \(\Delta\) is discrete
and cocompact, the action has smooth orbit cutoffs (`nonempty_harrisBallOrbitCutoff`). So
`nonempty_groupCohomologyEquivInvariantForms` and
`nonempty_groupCohomologyZeroEquivInvariantForms` from `Langlands.Analysis.SmoothFormResolution`
compute the group cohomology. Their forms are the zero extensions `smoothSections` of smooth
forms on the ball, with the twisted action `formRep`. In degree \(q+1\) the group cohomology is
the invariant closed forms modulo exterior derivatives of invariant forms, and in degree \(0\)
it is the invariant closed forms.
This is Borel–Wallach VII.2.2, printed pp. 139–140. The cutoffs allow torsion in \(\Delta\).

## Invariant forms and relative cochains

The forms of the resolution are the elements of `smoothSections`: smooth on the ball and zero
outside it, so each is the zero extension of a form on the ball. Such a form fixed by the
twisted action lies in `harrisInvariantForms`
(`mem_harrisInvariantForms_of_mem_invariants`). Conversely, an element of `smoothSections`
that lies in `harrisInvariantForms` is fixed by the twisted action
(`mem_invariants_of_mem_harrisInvariantForms`). On the ball this is the invariance condition,
and outside the ball both sides vanish. The larger space `harrisInvariantForms` constrains
only the restriction to the ball, so the converse is stated for `smoothSections` only.
`harrisInvariantsCochain` composes the inclusion `harrisInvariantsToForms` with
`harrisFormCochain`. By the Cartan criterion `mem_relativeCochains_of_differential` the result
is a relative \(K\)-equivariant cochain (`harrisInvariantsCochain_mem`). It vanishes when one
argument lies in the compact Lie algebra, and so does its differential, which is the cochain of
\(d\alpha\) (`chevalleyEilenbergDifferential_harrisInvariantsCochain`). It is injective
(`harrisInvariantsCochain_injective`). The cochain of a form determines the restriction of the
form to the ball (`apply_eq_zero_of_harrisFormCochain_eq_zero`), and a form in
`smoothSections` vanishes outside the ball, so it determines the whole form. Every relative
cochain \(c\) is the image of the invariant form `harrisCochainInvariant`
(`harrisInvariantsCochain_eq_of_val_eq`). The underlying form is `harrisCochainForm`, which is
defined on the ball and extended by zero, so it lies in `smoothSections`
(`harrisCochainForm_mem_smoothSections`). It is fixed by the twisted action
(`harrisCochainForm_mem_invariants`).

Consequently closed invariant forms correspond to cocycles. The form of a cocycle is closed
(`extDeriv_harrisCochainForm_eq_zero`), and the cochain of a closed form is a cocycle
(`harrisClosedCochain_mem`). This gives the linear equivalence `harrisClosedCocycleEquiv`
(`harrisClosedCocycle_bijective`). Exterior derivatives of invariant forms correspond to
coboundaries (`map_range_harrisFormDerivative`). Hence the quotients agree:
`HarishChandraPair.cohomologySuccEquivOfCocycles` gives the positive-degree isomorphism, and
`HarishChandraPair.cohomologyZeroEquivOfCocycles` with `harrisClosedCohomologyEquivZero` gives
degree zero, where there are no coboundaries. These two general equivalences take their module
structures by unification from the given equivalence, so that they apply to the cocycles of
the tensor product without a second instance search. This step is Borel–Wallach VII.2.5,
printed p. 141.

`nonempty_groupCohomology_equiv_harrisTensorCohomology` composes the three isomorphisms.
`harrisUnitarySmoothGroupCohomology` writes \(n=r+1\), takes the Lie action
`harrisUnitarySmoothLieAction Δ` and the derivative relation, and applies this with the basis
isomorphism `(Module.finBasis ℂ W).equivFun`. The retained source is
`borel-wallach-2000-continuous-cohomology-2nd-ed`, SHA-256
`05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
