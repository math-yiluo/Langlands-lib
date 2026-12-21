# Jacquet evaluations from Hilbert matrix coefficients

This is an analytic step in the smooth comparison for AGIKMS v3 Theorem 1.8.1, p. 27. It supplies the two parameter tests of `WeylLift.FiniteTests` from scalar matrix coefficients of operators and the Jacquet continuation of §1.8.

`fixedForm` pulls the varying target Whittaker form back along flat transport to the target exponent at zero. `fixedForm_inPicture` cancels the two target transports in the evaluation of `inPicture`. Thus the result is the actual target functional evaluated on the actual operator applied to the flat source section. `Continues.fixedForm_analytic` gives analytic dependence on each fixed smooth vector.

Under admissibility of the inducing representation on the target, `Continues.pairing` applies `inPicture_pairing`. For a fixed $K$-finite source vector, the outputs in the fixed picture lie in one finite-dimensional subspace. Their coordinates can be taken by continuous linear functionals on the Hilbert induction. The Jacquet form acts on smooth basis vectors in that subspace. Its values times the coordinates give a finite sum, so any scalar property containing analytic functions on the continuation domain and closed under finite sums and products passes from the coordinates to the pairing.

`WeylLift.FiniteTests.of_hilbert` takes meromorphy on the continuation domain for the unnormalized operator and continuity at zero for the normalized operator. These are hypotheses on evaluations against all continuous linear functionals on the target Hilbert space, with $K$-finite inputs. The proof does not assume that the Jacquet form itself extends continuously to the Hilbert space.
