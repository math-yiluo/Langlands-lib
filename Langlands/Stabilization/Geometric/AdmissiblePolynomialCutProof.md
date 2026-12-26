# Finiteness and the clopen polynomial cutoff

`admissiblePolynomialCut` proves `AdmissiblePolynomialCutStatement` for
the coefficient convention of Arthur, *A stable trace formula I*, §1,
pp. 15–16.

For a scalar in $F$ integral outside $S$, consider its coordinates in
$\prod_{w\in S} F_w$. Choose an open neighbourhood of zero by requiring
absolute value less than one at the archimedean places and integrality
at the finite places. If the difference of two such scalars belongs to
this neighbourhood, it is integral at every finite place and small at
infinity. The number field lemma
`eq_zero_of_forall_mem_adicCompletionIntegers_of_forall_lt_one` makes
the difference zero. By continuity of subtraction each point has a
neighbourhood whose pairwise differences satisfy these conditions. A
finite subcover shows that a compact set admits only finitely many such
scalars.

Apply this to each coefficient through the degree bound at $v$. Mapping
a polynomial into the completion preserves its degree by injectivity.
The finite vector of coefficients therefore determines each possible
global polynomial, proving `finite_polynomials`.

Include zero among the forbidden polynomials and add all the integral
diagonal polynomials in the bounds whose trailing coefficient fails the
unit condition. None belongs to the given admissible family. For each
prescribed and forbidden pair, choose a coefficient where they differ
at $v$. The open valuation ball about the prescribed coefficient of
radius the valuation of their difference is clopen and excludes the
forbidden value. Take the intersection of these cylinders over the
forbidden family and the union over the prescribed family. Both
operations are finite. This cutoff keeps every prescribed polynomial
and removes every possible obstruction in the bounds.
