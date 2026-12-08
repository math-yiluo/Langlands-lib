# Geometric instability of Moy–Prasad Lie cosets

Let \(F\) be a nonarchimedean local field of characteristic zero or positive
characteristic and \(G\) a connected reductive group over \(F\). Both statements
use supplied `ParahoricBuildingData` satisfying `SatisfiesApartmentAxioms`
and `MinimalCongruentCentralizerOrder`. The point \(x\) lies in its apartment,
and \(r\) is any real depth.

`DegenerateLieCosetIsUnstableStatement` states the second assertion of
Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition
13.6.7 (p. 481) in this setting. `LieCosetUnstableIffDegenerateStatement` states
Proposition 13.7.4(2) (pp. 483–484) in the same setting. The coset of \(X\) in
\(\mathfrak g_{x,r}/\mathfrak g_{x,r+}\) is degenerate when it contains an
element contracted by an \(F\)-rational cocharacter, as in Definition 13.6.5.
Kaletha and Prasad, *Corrections and additions*, 1 November 2024, p. 49, updates
the root-system reference at the end of §13.6.2 to 8.4.8(3).

The statements take `MoyPrasadModelStatement`, `CentralizerModelStatement`,
`AffineRootGroupModelStatement` and `MinimalCongruentOrderStatement` as
inputs. `ParahoricBuildingData.lieFiltrationData` constructs the Lie lattices
from the centralizer and affine root group models, using the order statement to
order the centralizer Lie lattices. The neutral model attached to the supplied
`SpecialFibreQuotientData` is identified with the depth-zero Moy–Prasad model.
The supplied quotient represents the fppf quotient of its special fibre by
the unipotent radical. The action on the grade is specified by equality of
group scheme morphisms after precomposition with the quotient projection.
`moyPrasadSpecialFibreGradedQuotient_descends` supplies this representation.

`ParahoricBuildingData.isMoyPrasadLieGradeUnstable` computes the vector for
this action by shifting the depth to \(t=r+n\) with \(n=\lceil-r\rceil_+\).
Multiplication by the \(n\)-th power of a uniformizer transports the lattices
and their strict versions by the periodicity in §13.3.1. At depth \(t\), the
integral tangent vector representing the scaled \(X\) is reduced and
projected to the special-fibre quotient. `moyPrasadGradedLieCoordinates`
identifies that vector with the grade of the scaled representative.
The predicate extends both vector and action to an algebraic closure of the
residue field and tests whether zero belongs to the Zariski closure of the
image of the orbit map.
