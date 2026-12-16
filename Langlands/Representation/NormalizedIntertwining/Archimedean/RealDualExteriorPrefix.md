# Upper exponents in exterior degrees zero and one

For a real rank-two discrete series with parameter $d$ of weight at least two, take any centered segment quotient of length $k+1$. Fix a trace shift $c$. `RealDualExteriorPrefix` states that every parameter in the central support of the shifted dual exterior tensor in degree at most one contains the descending string of length $k$ starting at
$$d.\mathrm{exponent}+d.\mathrm{weight}/2+c+k/2.$$
The inclusion is a multiset inequality. No assertion about the last upper position is needed.

`realDualExteriorPrefix` inducts on the segment length. For a singleton the required string is empty. In greater length `realDualExteriorSegment` forces the highest exponent to be present, since its absence requires at least the segment length in exterior degree. Split off the top singleton by `realDualExteriorCuts`. The estimate on the shorter tail, from `realDualExteriorSegment` or `realDualExteriorSingleton`, puts its largest possible real part one step below the top. Hence the top occurs in the singleton summand. The tail still has degree at most one. Shift its inductive multiset inclusion by $-1/2$ and add the singleton inclusion to obtain the full claim.
