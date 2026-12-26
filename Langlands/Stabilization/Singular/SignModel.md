# A presentation of the sign of an inner form

Kottwitz, *Sign changes in harmonic analysis on reductive groups* (1983),
pp. 291–292, takes the central boundary of the cocycle for an inner twisting
from a quasi-split group, then applies the character of the center induced by
the half-sum of positive roots. In characteristic zero both operations can be
performed on Galois cochains. For a local field the resulting class determines
the sign by the local invariant as on p. 297. On two-torsion this is the test
for zero in `brauerSign`.

For a group $G/F$, `SignModel` chooses a `QuasiSplitInnerForm` with its actual
finite Galois extension, isomorphism and adjoint discrepancy cocycle, and an
embedding of that extension in $\Omega$. `signDiscrepancy` refines the scheme
cocycle along this embedding and evaluates on the identity and each Galois
automorphism. The model includes the simply connected cover $C$ of the
adjoint group of the quasi-split form. Its lift is a locally constant cochain
in $C(\Omega)$ projecting to these values with central defect for the ordinary
coefficient action `signAction`. The character on the center satisfies
`GeometricRho`. Locally constant orbits and character invariance are recorded
so `presentation` yields the data for the sign calculation over a Galois
extension.

`SignModelStatement` asserts for connected reductive $G$ in characteristic
zero and an algebraic closure $\Omega$ that such a model exists. Each fixed
model gives a unique sign by the zero test on the represented class. For every
choice of inner form, embedding and simply connected cover, the required lift
exists. Independence across models and the product over places require further
comparisons. Over a number field the sign calculation at a place uses the
localized class.
