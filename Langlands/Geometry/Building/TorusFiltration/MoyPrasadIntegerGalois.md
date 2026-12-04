# Galois compatibility of the integer-shift torus comparison

Let \(F\) be a nonarchimedean local field, \(K\) its maximal unramified
extension in the separable closure, and \(T\) the base change of an
\(F\)-torus to \(K\). The additive equivalence `torusGenericLieConjugate`
is the coefficient action on the actual generic Lie algebra, transported
through `GenericLie.equiv`. Its underlying function is, by definition, the
action `σL` written into `MinimalCongruentMoyPrasadGaloisStatement`.
Given `MinimalCongruentUnramifiedDescentStatement`,
`minimalCongruentLie_mem_galois` realizes the lattice at each nonnegative
depth as the Lie lattice of a descended smooth model. It uses
`lieMap_coefficientConjugateLie` to show that the image of an integral tangent
remains in that lattice.

For \(1 \le r \le s \le r+\lfloor r\rfloor\), the proof descends the
smooth model at \(r-\lfloor r\rfloor\) to the integers of \(F\). A
uniformizer of \(F\) still generates the maximal ideal after unramified
extension, so its \(\lfloor r\rfloor\)th power is a fixed generator of
the congruence ideal. With this scalar,
`congruenceLieHom_coefficientConjugateKernel_representatives` expresses the
reduced point by evaluation on an integral tangent and gives conjugate
representatives for the two congruence–Lie classes. The generic point of the conjugate
kernel section is the coefficient conjugate `rationalConjugate` of the
original point.

`minimalCongruentMoyPrasadHom_of_model` transfers both class formulas
from the base change of the descended model to the original comparison.
Any two representatives of the same Lie class differ by a vector in
the depth-\(s\) lattice. That lattice is stable, so the two conjugated
representatives still define the same class. This proves
`minimalCongruentMoyPrasad_integer_galois`, the first clause of
`MinimalCongruentMoyPrasadGaloisStatement`, with the original
`CongruenceModelLieLatticeStatement` and
`CongruenceLieFunctorialityStatement` arguments to `minimalCongruentMoyPrasad`.
Both results take the descent statement as a hypothesis; the module
`Langlands.Geometry.Building.TorusFiltration.GaloisStability` proves it as
`minimalCongruentUnramifiedDescentStatement`.

The evaluation calculation uses Kaletha and Prasad, *Bruhat–Tits
Theory: A New Approach* (2023), Proposition A.5.19(3) and Remark A.5.20
(printed pp. 642–643). Proposition B.10.16 (printed p. 694) constructs
the comparison using the fractional-depth model, and Remark B.10.15
in the corrections of 1 November 2024 (p. 50) supplies its descent.
