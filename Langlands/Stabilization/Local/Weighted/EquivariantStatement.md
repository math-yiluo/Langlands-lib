# Extension of the invariant weighted integral to almost compact tests

`EquivariantLaws` formulates the linear recursion of Mœglin–Waldspurger,
vol. 1, II.1.6 (pp. 197–198) and a criterion for the extension used there.
It uses the almost compact space of `HeightChart` and the two quotients of
`OrbitalChart`. Haar measures are fixed throughout.

Assume that the weighted difference annihilates the common kernel of the
compact orbital forms. On a compact class its induced functional evaluates
to the modified integral minus the sum of the lower integrals on the
weighted character maps. If there are no proper Levi terms, as for $M=G$,
this value is just the modified integral.

The difference depends on finitely many height slices at every source
vector if and only if the compact quotient map has a unique linear extension
satisfying `ExtendsWeighted`. For any such extension and any finite set of
heights controlling a given source vector, evaluation is obtained by
summing the compact components at those heights and applying the compact
functional. In particular the evaluation is independent of the finite set.
The criterion abstracts the use of height cutoffs in II.1.6. It does not
assert finite height dependence or the kernel condition for any particular
weighted character construction.
