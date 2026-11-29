# Cocycle reduction to the derived subgroup of a split reductive group

Let \(L/k\) be a field extension, let \(C\) be a connected reductive group
over \(k\) with a split maximal torus, and let \(D\to C\) represent its
derived subgroup. `splitReductiveCocycleDerivedReduction` proves that if
every \(D\)-cocycle on \(\operatorname{Spec}L\to\operatorname{Spec}k\) is a
coboundary, then every \(C\)-cocycle on that cover is a coboundary.

`cocenterQuotientExistence` supplies the actual quotient \(q:C\to Q\) by
\(D\). The split maximal torus \(T\) makes \(Q\) split, and over \(L\) the
map \(T_L\to Q_L\) is surjective on cocharacters. Every point of \(Q(L)\)
is a product of cocharacter values. Lifting the cocharacters lifts their
product to \(T(L)\).

Hilbert 90 gives a trivializing cochain for the image of the cocycle in \(Q\).
Lift this cochain to \(C(L)\) by the torus point calculation.
`Cocycle.kernelTwist` carries the adjusted cocycle into the actual kernel
of \(q\) on every test scheme. The isomorphism from the supplied derived
subgroup to that kernel transfers a \(D\)-valued coboundary witness back to
the original \(C\)-cocycle over \(L\).

This gives a field-cover version of the split cocenter argument in the proof
of Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8,
Proposition 6.22, printed p. 378 (PDF p. 388). [Chapter 6, Galois cohomology](https://www.sciencedirect.com/science/article/pii/S0079816908620711).
