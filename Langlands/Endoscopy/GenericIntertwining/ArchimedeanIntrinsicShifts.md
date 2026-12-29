# Intrinsic arguments of restricted weights

`exponentVector z` is the complex vector \(\sum_y z_y y\) of a finite
expansion in integral split central cocharacters. Here `asComplex` casts
the coordinates to the complex numbers. `weightShift_dot` expresses the
shift at the restriction of any lattice weight as its bilinear dot
product with this vector.

The key point in `exponentVector_ext` is that the central cocharacters
are real. If two expansions give equal shifts on every restriction of a
central cocharacter, their difference vector \(v\) pairs to zero with
each of these cocharacters. Hence it pairs to zero with the conjugate
of either exponent vector, by expansion of the sum. Thus
\(\overline v\cdot v=0\), which forces \(v=0\).
For expansions giving the same analytic parameter `twist_eval` supplies
the required equalities by cancelling the nonzero scale \(e\). This
proves `SplitMatrices.weightShift_eq` on every restricted lattice weight.

Under `SplitMatrices.Spans`, `lift` chooses a complex linear right
inverse of the surjective twist map. `shift` evaluates weights on this
expansion and `shiftMap` gives the resulting linear functional of the
analytic parameter. For a central cocharacter \(x\), `shift_eval` gives
the argument \(\nu(x)/e\) on its restriction. The independence proved
in `shift_twist` is for restricted lattice weights. The ambient type
`Weight n` also contains arbitrary integer-valued functions.
