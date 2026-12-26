# The local defect on twisted orbital charts

`Twisted.TwistedRealizationStatement` combines the geometric and spectral
steps in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.4.4, pp. 975–978, on nonarchimedean source spaces.
It is a conditional result for the following inputs.

* `ComparisonInputs` fixes the invariant recursion and the endoscopic
  rows with descent through Levi transfer. `RegularIntegral` identifies
  the uncorrected row on common regular evaluations with the
  [Iwasawa hull integral](TwistedArthur.md). The projection, volume,
  compatible Haar coordinates and proper Levi data are supplied.
* `LinkData` supplies the compact recursions, their identifications,
  the individual endoscopic link data and the lower comparison
  hypotheses. [BoundData](TwistedBounds.md) specifies the intermediate
  regular integrals, transfers respecting the common parameter cutoffs,
  and compact support for stable rows before the ambient sums.
* [Stable coordinates](TwistedPatching.md) are given on both spaces. The
  Levi label maps into the common parameter space compatibly on the
  regular locus, with compact preimages of compact sets. The two local
  induction hypotheses are assumed. For every Levi label there must be
  an ambient centre with the paired equisingular expansions `GermRows`,
  including comparison of the top germs away from exceptional classes.
  `atLabel` takes the local finite dimensionality proof as an argument.
  The expansions are required for any such proofs.

## Conclusions

The domain of the linear map `epsilon` is exactly `Admissible`, imposing
the exceptional restriction in the special case. The map is determined
by the common regular evaluations and differs from the ordinary theta
map minus the endoscopic theta map by a compact correction. On a single
stable fibre it computes the defect using the component at that height.
On the whole geometric subspace the sum of the component functionals has
finite support and computes the defect.

One linear choice of representatives is bi-invariant under a compact
open subgroup for each input. For a common regular point $p$ there is a
transfer lift supported over its label. For **any** lift $d$ of that
evaluation, `OrbitFormula` gives the normalized integral of the height
slice of the representative on a test $f$ in the domain as

$$
  I^{\mathcal E}_{\mathrm{sum}}(d,[f])
  - J(p,f) + \sum_l I_l(p,\phi_l(f)).
$$

Here the sum on the left of the subtraction is `LeviTransfers.weighted`,
using the stable rows of the comparison. The last sum is precisely the
lower part of the invariant recursion. This uses vol. 1, II.1.2,
pp. 185–186, II.1.6, II.1.12 and II.1.15.

For each realization of the split torus, `UniformSpectrum` transports
the same representatives to the projected height lattice. For any
specified rays and family of linear forms for which both theta classes
have the rapid decay and rationality properties, the conclusion holds
for the linear span of the family. Existence of the geometric inputs
and the two theta estimates for the representation families of VIII.1.7
are outside this implication.
