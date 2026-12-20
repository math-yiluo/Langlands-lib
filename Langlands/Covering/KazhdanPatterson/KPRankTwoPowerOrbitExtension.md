# Realizing the projected orbit of a regular power

Fix a rational matrix $x$ with $x^n$ regular semisimple. Given a continuous compactly supported test $u$ on the covering group modulo the positive split centre, `powerOrbitExtension` chooses a continuous compactly supported test on the ordinary determinant-norm-one group. Its restriction to the class of $x$ equals the projected orbital function of $u$ at the lift of $x^n$. The test may depend on the root. No compatibility of extensions on other classes is used.

`regularPowerOrbit_compact` first uses closedness of the norm-one orbit of $x^n$. Its centralizer is the centralizer of $x$ by `mem_powerCentralizer_iff`. The representative formula for the projected orbital function thus lets us apply `projectedOrbit_compact`. Next `kp_regular_of_power` gives regularity of the root. Its orbit is closed as well, so `closedOrbitExtension` and its restriction identity give `powerOrbitExtension_spec`. The formula on lifted representatives is `powerOrbitExtension_mk`.

Finally `coveringClassPeriod_eq_ordinary` rewrites the projected period of this class as the ordinary class integral for the extension. It applies the two periodization formulas `coveringClassPeriod_power` and `rationalClassKernel_eq_series` on the common centralizer quotient. This keeps the base measure and window unchanged.
