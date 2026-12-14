# The compact Cartan fundamental series and upward translation

`compactCartanFundamentalSeries` proves `CompactCartanFundamentalSeriesStatement`.
The construction uses one family of Zuckerman cohomology modules for the
whole chamber. Given a positive system $\Delta$, choose a regular element
$X_0$ defining it. Take the complex Cartan in the compact algebra as relative
subalgebra and the number of positive compact roots as degree. These choices
are independent of the parameter and of the translation.

## The middle degree family

For each regular $\lambda$ in the chamber with $\lambda-\rho$ analytically
integral and $\lambda+\rho-2\rho_K$ dominant integral for the compact group,
use `middleVermaModule` at $\lambda$. Finite weight multiplicities of the
lowest Verma module give admissibility. Vanishing above and below the chosen
degree reduces the Euler characteristic on compact tests to the middle term.
The compact Weyl numerator calculation then gives the full Blattner spectrum.

`Zuckerman.middleVermaModule_unitarizable` uses the same concentration to
obtain a positive invariant form. Shifted integrality makes the parameter
imaginary, and the chamber condition gives strict dominance. The weight
signature calculation for the lowest Verma module deforms the parameter to
$(1+t^2)^2\lambda$. Nondegeneracy on each weight space allows the limiting
Gram calculation on scaled root words to determine the signature at zero.
Each root partition contributes the sign given by the parity of its number
of compact parts. The cohomological signature formula and cancellation of
these signs give positivity in the middle degree.

`Zuckerman.fundamentalSeriesFamily_of_unitaryMiddle` combines this form with
the intersection property of nonzero submodules. For the latter, translation
by a sufficiently large multiple of $2\rho$ detects submodules and forces
the shifted bottom type, which has multiplicity one. In the original module,
the orthogonal complement of any nonzero submodule must vanish. Admissibility
and separation by compact-finite functionals then imply that the submodule
is the entire module. The bottom multiplicity also gives nonvanishing.

## Central character and translations

`Zuckerman.fundamentalSeries_of_family` selects the family member at the
original parameter and applies the scalar central character calculation for
lowest Verma cohomology. For every dominant analytically integral $\mu$,
`exists_translation_lowestVermaGKModule` supplies a finite-dimensional
irreducible factor of highest weight $\mu$ for the full positive system.
The tensor identity and the central splitting on Verma modules identify the
entire generalized block at $\lambda+\mu$ in the tensor product with the
family member at $\lambda+\mu$. The shift preserves the chamber, shifted
integrality and the compact bottom weight conditions. Hence irreducibility,
admissibility and the positive invariant form transfer along this equivalence
for every upward translation of the same original module. The argument
requires no separate integrality hypothesis on $\rho$.
