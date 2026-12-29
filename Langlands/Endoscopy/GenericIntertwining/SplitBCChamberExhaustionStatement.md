# Chamber labels for all parabolics with a fixed split classical Levi

`Langlands.Endoscopy.GenericIntertwining.SplitBCChamberExhaustionStatement`
states a set equality for every \(p\)-adic field \(F\), either
\(\mathrm{Sp}_{2n}\) or \(\mathrm{SO}_{2n+1}\), and every set of standard
cuts \(c\). Write \(M_c\) for the Levi of `SplitBC.standardParabolic F c`.
The two sets are subsets of `LeviParabolic M_c`.

* `parabolicsWithLevi` takes the conjugates of standard decompositions
  by elements of the group of \(F\)-points that carry the standard Levi
  of the chosen decomposition onto \(M_c\).
* The other set consists of `SplitBC.chamberParabolic F c lab h` for all
  integer labels on the coordinates satisfying `SplitBC.IsChamberLabel c lab`.
  Such a label is constant on each coordinate block of \(M_c\), separates
  distinct blocks, and takes opposite values on mirror coordinates.
  Ordering by increasing label gives the upper block triangular subgroup.
  Requiring identity diagonal blocks gives its unipotent radical.

The equality includes both the parabolic subgroup and the unipotent
radical. Different integer labels can give the same decomposition.
This allows a comparison of intertwining integrals indexed by chamber
labels to apply to every pair in \(\mathcal P(M_c)\).

## Mathematical origin

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups* (2013), §2.3, p. 80 (PDF p. 96), defines
\(\mathcal P(M)\) by its Levi component. The set equality is a derived
description for the split matrix models. In these models a signed
permutation carrying one standard Levi to another transports the standard
block order to a self-dual order. Conversely, sorting the mirrored block
pairs of a self-dual order gives standard cuts after a signed permutation.
The rational Levi transporter calculation used in
`splitBC_parabolicsWithLevi_finite` explains why it suffices to consider
such permutations. The module states the equality without proving it.

Literature `arthur-2013-endoscopic-classification`, SHA-256
`a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
