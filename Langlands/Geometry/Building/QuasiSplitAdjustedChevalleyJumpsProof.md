# Jump sets and special points at the adjusted Chevalley point

The theorem `Langlands.Geometry.Building.quasiSplitAdjustedChevalleyJumps`
proves `QuasiSplitAdjustedChevalleyJumpsStatement`. The mathematical
inputs are Construction 6.1.18 (printed pp. 206–207), Fact 6.5.1
(p. 230), and Proposition 6.4.11 (p. 228) of Kaletha and Prasad,
*Bruhat–Tits Theory: A New Approach* (2023).

## Adjustment

The fiber of an actual relative root is nonempty and is a single Galois
orbit. For compatible lifts \(\beta\) of \(a\) and \(\gamma\) of \(2a\),
the root \(\gamma-\beta\) is a partner of \(\beta\) in its orbit. Reducedness
of the absolute root system excludes \(\gamma=2\beta\), and uniqueness
of the orbit partner identifies any two compatible pairs after a
simultaneous Galois conjugation. Thus the trace-one correction
`rootFieldMu` is independent of the compatible pair. The partner
construction gives the quadratic tower \(k_\gamma\subseteq k_\beta\).
Applying `rootFieldMu_mem_valueLattice` to this tower shows that its
correction lies in \(v_\beta\mathbb Z\).

The function on simple relative characters assigns \(\mu/2\) wherever
there is a compatible pair and zero otherwise. The theorem
`GaloisCompatiblePinningData.exists_eval_simpleRestriction` realizes these
values by a vector \(w\). A lift of \(2a\) in a compatible pair restricts
to a relative root, so the assigned value is zero whenever \(2a\) is
absent. Evaluating a functional of derivative \(a\) at \(o'=o-w\)
subtracts \(a(w)\), and a functional of derivative \(2a\) loses \(2a(w)\).

## Affine roots

For a simple root with no double,
`rootFieldChevalleyJumps_of_simpleRoot` gives the step \(v_\beta\) for
both affine-root sets. In a multipliable simple direction,
`exists_unitaryChevalleyJumps_of_simpleRoot` gives the trace-one shifted
formulas at the chosen pinning using the actual quadratic root fields.
The adjustment evaluation is \(\mu/2\) there. This gives
\((v_\beta/2)\mathbb Z\) for extended roots of derivative \(a\) and
\(v_\beta\mathbb Z\) for ordinary roots of derivative \(a\). The ordinary
roots of derivative \(2a\) have levels in \(v_\beta\mathbb Z\) when the
two field steps agree and in \(v_\beta(2\mathbb Z+1)\) otherwise.
Galois invariance of the field steps makes these formulas apply to
every lift in the respective fibers.

The simple relative roots are the restrictions of the pinning's simple
roots for a generic integral cocharacter. The simple formulas supply
an extended affine root through \(o'\) in every simple direction.
By `IntegerValuationBuildingData.exists_normalizer_to_simple`, any
indivisible direction can therefore be moved to a simple direction by
a normalizer element fixing \(o'\). Its scalar extension transports
absolute lifts by the character restriction square. Since the extended
element is defined over the base field, its Weyl action commutes with
Galois, preserving the stabilizer and hence the field of each transported
lift. Normalizer conjugation preserves both affine-root sets and the
value of the functional at \(o'\). This transports the formulas,
including the formula in the doubled direction when that root exists.

## Special points

The extended jump formula gives a vanishing root at \(o'\) in each
indivisible direction. At \(o=o'+w\), the evaluation of \(w\) in a
simple direction without a double is zero. In a multipliable
simple direction, it lies in \((v_\beta/2)\mathbb Z\) because
\(\mu\in v_\beta\mathbb Z\). The simple-direction criterion then gives
specialness of \(o\).

For either origin \(x_0\), compare the affine functional of derivative
\(a\) that vanishes at \(x_0+w'\) with an extended affine root of the
same derivative that vanishes at \(x_0\). Their difference is constant
and equals \(-a(w')\). Evaluating both at \(o'\) shows that the first
belongs to the extended affine-root set exactly when \(a(w')\in J_a\).
The equivalence uses closure of the jump lattice under subtraction and
negation. Applying the geometric specialness criteria to this test gives
the two quantifiers over indivisible directions and over the simple
directions of the pinning.
