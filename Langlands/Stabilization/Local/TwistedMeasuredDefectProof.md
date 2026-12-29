# Evaluation of the compact correction

`twistedMeasuredDefect` implements the subtraction in
Mœglin–Waldspurger VIII.4.1 and VIII.4.4, vol. 2, pp. 970–972 and 975–978. The two
constructions use the same regular mass in the Levi. It is normalized
by the square root of the absolute Levi discriminant, with quotient
measure from the Levi and neutral centralizer. The test carries the
ambient measure line, and the geometric distribution carries the dual
Levi line, as in II.1.1–2, vol. 1, pp. 184–186.

1. Fix a common regular mass and a test. Write \(C_E,C_O\) for the
   endoscopic and ordinary compact values. `MeasuredLink.compact_apply`
   expands \(C_E\) and `twistedInvariant` gives the ordinary invariant
   forms \(I_l\) and the corresponding expansion of \(C_O\). Introduce
   \(S=\sum_l I_l(\gamma,{}^c\theta_l^{\mathcal E} f)\). In \(C_E-S\),
   `proper` cancels all terms below the top. At the top, `diagonal`,
   `atTop` and `atTopE` identify the remainder with \(I^{\mathcal E}-I\).
   In \(C_O-S\), `above` cancels every term above the bottom. At the
   bottom `atBottom` evaluates the ordinary theta map minus the endoscopic
   theta map on the regular mass. Thus
   \[
     I^{\mathcal E}-I=(C_E-C_O)+(C_O-S).
   \]
   The two differences have opposite orders. In particular the theta
   term has the order forced by subtracting the links on p. 976. This
   reverses the order of the theta maps printed just after VIII.4.4(5)
   on p. 977, as explained in [TwistedSchwartz](TwistedSchwartz.md).
2. A regular mass is carried by its twisted orbit. A test vanishing on
   that orbit gives a zero integrand on every quotient representative.
   Use `twistedGeometric` for the ordinary compact form and map its
   compact bound to the label space. Invariance identifies the labels
   at two points with intersecting orbits. For the endoscopic form use
   `twistedMeasuredDescent` on the locus containing all common regular
   labels. Outside the union of these compact bounds both terms vanish.
3. This gives the exterior identity required by `twistedPatching`.
   With both local induction hypotheses and the compatible germ
   expansions, patching realizes the local map on the subspace of tests
   vanishing near the exceptional classes. It also gives the finite
   height evaluation on every geometric distribution. Evaluate the compact class
   of the realization at a regular mass, using `Epsilon.evaluation`
   and `twistedSupport` to pass from almost compact to compact
   evaluation. Cancel the same theta difference in the two formulas
   to identify the value of this class with the measured correction.
