# Ordinary weights with a locally trivial global cocycle

The ordinary sum in Arthur, *The Endoscopic Classification of Representations*,
§3.2, (3.2.3)–(3.2.4), pp. 134–136, uses a coefficient on elliptic
classes. The adelic spectral family uses `mwCoefficient` on a representative.
`HeckeOrdinaryWeightStatement` compares these conventions using
`Coefficient.mwArthurCoefficient`, the comparison for Mœglin–Waldspurger
VI.5.1 and Arthur (3.2.4). Here an ordinary global datum `d : S.Datum`
may have a nontrivial cocycle which becomes a coboundary at each place.

## The two indices

For any `GlobalData` on this datum, `theta` proves that the induced
map on the free quotient of the coinvariants of the ambient character
module is the identity. Indeed, every complex character of that lattice
pulls back along the quotient to the evaluation at a point of the centre.
The twist fixes this point. The descent identity for the action then
shows that every such character takes equal values on a vector and its
image. Integral linear functionals followed by powers of two separate
vectors of this free lattice. `arthurDeterminant` now gives surjectivity
of the restriction map used in the coefficient comparison.

Assume `S.L.IsReductiveModel`. The subgroup `outKernel` contains the
endoscopic dual group. For the reverse inclusion, take an element acting
by an inner automorphism and divide out the element of the endoscopic
dual inducing that action. The result centralizes the endoscopic dual.
At one infinite place the localization is a standard datum with the same
dual groups. `StandardOutKernel.mem_dual_of_commute` applied there puts
the quotient element in the endoscopic dual. Thus `out` and `defect` give
`outKernel = d.datum.dual` and `centralDefect = 1`. Under
`HasDiagonalCartan d.datum.dual` the two index calculations yield
equality of the MW and Arthur coefficients and positivity by `compare`.

## From a representative to a class

For arbitrary global data on equivalent representatives with the same
Galois projection, `orders` identifies both localization kernel orders.
It applies `CoefficientProof.kernelOrder_eq` to the identity on the
ambient centre and to the conjugating element on the endoscopic centres.
The splitting of the first datum supplies lifts on both groups. The
barred centre and outer orders are invariant under the same equivalence.
For a relevant elliptic datum with the setting's projection, `arthur`
therefore identifies the Arthur coefficient with `Setting.iota` using a
realized representative of the class. This step needs neither matrix
hypothesis above.

`proper` combines these conclusions on a transfer link of a Hecke diagram.
For any global data on its representative with the given projection, under
the reductivity and Cartan hypotheses the MW weight cast to the complex
numbers is exactly the coefficient of `D.proper i`. The rational class
coefficient is positive. The module proves the component lemmas and states
the combined result.
