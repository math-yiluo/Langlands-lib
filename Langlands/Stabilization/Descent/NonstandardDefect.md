# Removing the exceptional discrepancy in VII.9.7

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.9.7, pp. 931–932, isolate one maximal datum for which the
smaller nonstandard comparisons do not suffice. The extra term in the
calculation of VII.8.4 (1) is $C(\tilde G)X(t)$. In the order of (2) on
p. 932 the discrepancy is

$$
X(t)=S^{G_2}(SA^{G_2}_{\rm unip}(V),f_2(t))
     -S^{G_1}(SA^{G_1}_{\rm unip}(V),f_1(t)).
$$

`Auxiliary` fixes a system of geometric coefficients, a global exceptional
parameter $z$ of one entry, the two assignments of descended tests and a
nonzero complex scalar. `Comparison.difference` evaluates this expression
in the local Haar coordinates of the comparison. `Corrected` assumes that
the endoscopic parameter coefficient at $z$ evaluated on each auxiliary
test $t$ equals the invariant one plus the extra term.

`Lifts` encodes the use of the lifting argument in the last lines of
VII.9.7. For each product of first Lie algebra tests $f$ we require one
auxiliary test whose two descended tests extend products $h,g$ along the
exponential graphs. Both $h$ and $f$ match $g$ near zero in the common
orbital parameters, place by place. The neighborhood can depend on the
place and on the tests. This is a hypothesis on product representatives.

`NonstandardDefectStatement` assumes local transfer in both directions,
common nilpotent parameters, the extension and support conditions of the
two charts and finite slices on both sides. For the auxiliary system it
assumes compatibility at the centre, rational and endoscopic localization
and `ExceptionalVI54Statement`. The spectral stabilization of the twisted
trace formula supplies this last input in MW X.8.5 (1), p. 1247.
Under `Corrected` and `Lifts` the two coefficients at $z$ agree, $X$
vanishes on all tests and the unipotent tensors correspond.

This is the last implication of the argument. It leaves open the
construction of the auxiliary datum from a global nonstandard triple,
the calculation of the corrected identity by induction and the geometric
lifting assertion.
