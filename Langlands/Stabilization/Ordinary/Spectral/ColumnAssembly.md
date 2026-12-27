# From adelic cancellation to the full spectral columns

Arthur, *A stable trace formula I*, §7, pp. 98–100, states Global
Theorems 2 and 2′. The calculation below is a conditional deduction
motivated by §8, pp. 111–113, (8.10)–(8.15), and §10, pp. 144–146,
Proposition 10.7 and Corollary 10.8. Its ordinary coefficient is
`spectralCoefficient` of §3, pp. 45–46, (3.11)–(3.12).

## Discrete coefficients

Fix orbit induction data, an extension of the ordinary labels
preserving the induction multisets, and ordinary `GlobalLabels`.
`Placement` chooses a site of an adelic character diagram at the
target and one for each proper Levi. The maps `targetLabels` and
`leviLabels` use the ordinary identifications with the spherical
local classes before embedding them in the enlarged sets.

At each site the placement includes `SphericalPairs`. The discrete
column at the target must be the sum of the assembled pair
coefficients over the target outside labels. For the proper Levis
the pair coefficients themselves define the discrete entries of
`terms`. The ratios on the enlarged labels must agree on the
ordinary fibres with those of `OutsideData` at the specified twist.

Assume `Cancelled` at these sites, meaning the discrete coefficient
comparison in every infinitesimal character summand. On the ordinary
discrete image, `target_eq` uses the sum of the spherical fibre.
Outside this image all pair coefficients vanish, including at an
ordinary class absent from the discrete set. The same pair calculation
at each proper Levi gives `agreement`, including zero on additional
outside labels and on additional discrete classes. These results
construct `RestrictionData`.

## Proper terms

Assume transfer compatibility, the convergence conditions of
`PrincipalColumns`, and stable branch expansions with a jointly
summable array as in `OutsideColumns`. The latter also needs the
extension indexing, outside factor identities and discrete column
identities. These give the required equality of transferred Levi
weights with the sums in `terms`.

* `comparison` uses the stable induction formulas at all contributing
  data to deduce equality with the ordinary coefficient on the
  embedded labels and zero elsewhere.
* `support` assumes this equality, the stable induction formulas
  away from a distinguished datum, and the nonzero weight, right
  inverse and column convergence at that datum. It gives support
  of the remaining stable coefficient in a set containing the
  discrete support and all inductions of nonzero proper weights.

These deductions use the placement and identities as inputs. They
do not construct the endoscopic label systems, prove the required
lower comparisons or identify the distinguished datum with a
principal endoscopic group.
