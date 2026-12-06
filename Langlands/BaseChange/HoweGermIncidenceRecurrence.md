# Adams substitution for the incidence-table pairing

Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, I 9–10 (printed pp. 855–856) and
V 11 (printed pp. 877–878), uses the number of zero-one tables with
given row and column sums for the complete/elementary pairing. The
comparison in VII 2 (printed p. 887) recovers the germ polynomial from
these pairings.

`incidenceCount_embDomain` inserts zero rows along a row embedding.
Every row used in a column belongs to the support of the exponent vector,
so a table with the extended row sums restricts to a unique table on the
original row set. For the embedding that enumerates the support in
increasing order, the restricted row sums are the parts of
`exponentBlockShape`. `coeff_howeGermPolynomial_eq_shapePairing` applies
this bijection to each summand of `howeGermPolynomial`.

If the upper pairings vanish on shapes with a part indivisible by \(f\)
and otherwise agree with the lower pairings on the divided shape, then
`howeGermIncidenceRecurrence` applies the coefficient comparison to obtain
the substitution \(X_i\mapsto X_i^f\). The shape-wise recurrence is a
hypothesis.
