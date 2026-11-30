# Totally complex quadratic splitting fields in type \(E_7\)

Module: `Langlands.GroupScheme.Rational.NumberFieldTypeE7QuadraticSplittingFieldProof`.

`numberFieldTypeE7QuadraticSplittingField` proves
`NumberFieldTypeE7QuadraticSplittingFieldStatement.{u}` (module
`Langlands.GroupScheme.Rational.NumberFieldTypeE7HasseInputs`) in every universe `u`, with
exactly the hypotheses of that statement. Let \(F\) be a number field and \(G\) a simply
connected, absolutely almost-simple group of type \(E_7\) over \(F\): an affine, locally
finite-type group scheme over \(\operatorname{Spec} F\) with Tits index data whose simple
vertices are numbered by `CartanMatrix.E 7`. Then there is an intermediate field \(E\) of
`SeparableClosure F` with \([E : F] = 2\) and \(E\) totally complex such that the base change
of \(G\) along \(\operatorname{Spec} E \to \operatorname{Spec} F\) is quasi-split.

## Proof

The proof is a one-line assembly of two results proved in other modules; it adds no new
argument.

1. `numberFieldTypeE7QuadraticSplittingReduction` (module
   `Rational/NumberFieldTypeE7QuadraticSplittingReduction`) proves
   `NumberFieldTypeE7QuadraticSplittingReductionStatement`, the implication
   `NumberFieldTotallyComplexTypeE7Statement.{u} →
   NumberFieldTypeE7QuadraticSplittingFieldStatement.{u}`.
2. `numberFieldTotallyComplexTypeE7` (module
   `Rational/NumberFieldTotallyComplexQuasiSplitTypeE8Proof`) proves
   `NumberFieldTotallyComplexTypeE7Statement.{u}`: over a totally complex number field,
   every cocycle of a quasi-split simply connected absolutely almost-simple group of type
   \(E_7\) on a finite Galois field cover is trivial.

The theorem is the application of the first to the second.

Inside the reduction, \(G\) is an inner twist of its quasi-split model \(H\) by a cocycle with
values in the adjoint group of \(H\). The centre of \(H\) is \(\mu_2\), so the obstruction to
lifting this cocycle to \(H\) is a Brauer class of \(F\) killed by \(2\). A totally complex
quadratic extension \(E\) of \(F\) kills that class; over \(E\) the cocycle lifts to \(H_E\),
where it is trivial by the vanishing of item 2, so \(G_E\) is isomorphic to the quasi-split
group \(H_E\).

## Origin

This is the type \(E_7\) case over number fields of V. Platonov and A. Rapinchuk, *Algebraic
Groups and Number Theory* (Academic Press, 1994), Chapter 6, §6.5, Proposition 6.16,
item (2), printed p. 335 (PDF p. 345): any \(K\)-group of type \(B_n\), \(C_n\) or \(E_7\) is
split over a suitable quadratic extension, which may be taken totally imaginary in the number
field case. "Split" is read here as "quasi-split", the same condition in type \(E_7\), whose
Dynkin diagram has no nontrivial symmetry. The proposition assumes that the first cohomology
of the split simply connected group vanishes over every totally imaginary extension; item 2
above supplies this hypothesis for all quasi-split simply connected groups of type \(E_7\)
over totally complex number fields.
