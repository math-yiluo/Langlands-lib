# Full Levi stabilizers for flags with distinct labels

This module supplies a return on the inducing data in a matrix case of the comparison in AGIKMS v3, Theorem 1.8.1. It treats a `ClassicalForm.FlagPair` with injective integer labels over a real or complex scalar field. The lift and the equivalence of the inducing representation with its pullback are inputs.

`WeylLift.leviConjugation` sends a target Levi element $m$ to $w^{-1}mw$ in the source Levi, using the given representative. Pulling a Hilbert representation back along this map gives `actFull`. Its restriction to the zero Levi agrees on each group element with the action used in smooth induction, and a split exponent transforms by `parameter`. For `actTwisted` the map first applies the prescribed inverse twist from the source Levi to the target Levi.

Distinct labels make every block diagonal matrix diagonal. Such matrices commute. The split part criterion then proves minimality, since a self-adjoint Lie algebra element centralizing the split part commutes with the regular element and hence is itself block diagonal. The group Levi is also commutative by the matrix support criterion and faithfulness of the realization.

When the zero Levi acts irreducibly and unitarily, each full Levi operator is scalar by the unitary commutant theorem. An equivalence to a pullback therefore gives equality of the actions, by surjectivity of the equivalence. In `ordinary_symmetry` and `twisted_symmetry` the identity operator consequently intertwines the actions and preserves any chosen continuous form. These conclusions use equivalence on the full Levi, including the split exponent.
