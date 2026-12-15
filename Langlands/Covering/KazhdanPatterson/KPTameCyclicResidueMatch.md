# Unit matching at rank-one elements with irreducible residual restriction

`kpTameCyclicResidueMatch` proves `KPTameCyclicResidueMatch`. Let $E/F$ have cyclic
data of degree $d$ and an integral basis, with $F$ of characteristic zero. Suppose
$\kappa$ has norm kernel and is trivial on units, $e_0$ is a unit with the prescribed
Galois sign, and both Haar measures give the integral subgroups mass one. For a
rank-one integral unit whose restriction has irreducible characteristic polynomial
modulo the maximal ideal of $F$, the restriction is regular semisimple and the
spherical units match there in the sense of `KappaMatchAt`.

This follows from three calculations.

* `isRegularElliptic_of_residue` gives regularity. Over the perfect residue field
  the irreducible polynomial is separable. The unit resultant and transfer factor
  formulas of `AuxiliaryTransferUnit` express the transfer factor as $\kappa(a)$
  with $a$ a unit, since its image is $e_0$ times a unit. Hence this factor is one.
* `cyclicInductionResidueConjugation` shows that the spherical unit agrees on the
  restricted orbit with the indicator of the conjugation box of the singleton
  under the integral subgroup. In rank one commutativity gives the same property.
  The determinant weight is trivial on the integral subgroup by hypothesis and on
  the regular centralizer by the norm kernel. Applying
  `weightedOrbitalIntegral_conjugationBox` to each orbit (with trivial weight in
  rank one) gives the reciprocal mass of the integral part of its centralizer.
* Evaluate the equality of pushed-forward centralizer measures from `KappaMatchAt`
  on the integral subgroup. `IsIntegralBasis.restriction_mem_iff` for a matrix and
  its inverse identifies the preimage with the rank-one integral subgroup.
  Thus the two masses agree.
