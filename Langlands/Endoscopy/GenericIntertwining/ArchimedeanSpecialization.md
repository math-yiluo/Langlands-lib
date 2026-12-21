# Hilbert tests for the smooth Whittaker equations

This specializes the reduction of AGIKMS v3 §§2.1–2.3 to the smooth induced models of Theorem 1.8.1, p. 27. The input `Chamber` supplies a local coefficient identity on a punctured neighbourhood, meromorphy of the coefficient, the rescaling of the intertwiner near zero, and the limit of the combined scalar. `Chamber.of_steps` constructs this input from ordered steps and compatible scalar data.

`WeylLift.HilbertTests` has three conditions on the operators, with no Whittaker functionals in the tests.

* The unnormalized family in the fixed compact picture has meromorphic Hilbert coefficients on the continuation domain for compact-finite inputs.
* The corresponding normalized coefficients are continuous at zero.
* At zero the normalized map, from the smooth topology to the target Hilbert space, is continuous. `continuous_embed_of_isometry` proves this last condition from equality of the two Hilbert norms on all smooth vectors. The proof uses continuity of the source embedding at zero.

For unitary inducing actions, `smooth_of_embed` applies the Fréchet closed graph theorem to the continuous injective embedding of the target into Hilbert induction. This upgrades the third condition to continuity into the smooth target, given that the operator already takes smooth values. `continuous_left` uses evaluation at $k\varepsilon$ on the compact restriction for a lift in the maximal compact that carries the parabolic.

`Chamber.smooth_whittaker` and `Chamber.smooth_exceptional` assume admissibility on the target Levi, unitary source inducing action, Jacquet continuation on each side, and continuity of the inducing forms composed with evaluation at the identity. The two initial regions for the Jacquet integrals may differ. The Hilbert tests imply the required tests against varying target Jacquet functionals via `FiniteTests.of_hilbert`. `Continues.continuous_of_one` gives continuity on smooth sections at zero. The specialization on compact-finite vectors thus extends by density to the smooth induction. The exceptional equation retains $\Omega^\varepsilon\circ L(\varepsilon)$ on the right and takes the source continuation on the transported parabolic.

These are conditional comparisons. In particular the Hilbert tests and the continuations must be established for the given data. The exceptional version here uses a lift inside the model group. For a reflection outside the special orthogonal group the connected comparison instead applies to the residual map as in `Component.Outer.liftOuter_iff`.
