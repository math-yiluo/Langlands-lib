# Rational orbit representatives for families on Cartans

`CartanPiecesStatement` supplies a measurable selection step for the
ordinary Lie algebra comparison in AGIKMS, *Local Intertwining Relations
and Co-tempered A-packets of Classical Groups*, Appendix D.3.

Work over a nonarchimedean local field of characteristic zero with a
kernel satisfying `IsKernel` and a system of rational Cartans `L`.
Let the parameter space have a topology with all open sets measurable.
Consider a family of invariant sets of regular Lie algebra elements,
each admitting a finite rational orbit transversal. Fix a continuous
section through the family in one of the listed Cartans. Assume that
on each listed Cartan the intersection with the family consists exactly
of the active values of finitely many continuous functions of the
parameter, with a measurable activity set for each function.

Then the parameter space admits a finite measurable cover. On each piece,
a fixed finite list of continuous Lie algebra valued functions on the
parameter space represents the rational orbits of the family exactly once.
One position in the list represents the orbit of the given section on the
whole piece. This is the predicate `OrbitPieces`.
