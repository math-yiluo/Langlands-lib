# Uniform derivative estimates on regular elliptic Cartan points

For each word of Cartan directions, `compactCartanTestEstimate` bounds the norm
of the corresponding derivative of the invariant integral by a constant times
a finite sum of Schwartz seminorms of the compactly supported test function.
Both the constant and the choice of seminorms are uniform in the test function
and the regular point of the rho-cover.

The proof applies `compactCartanTestEstimateReduction` to two estimates.
The integral bound `compactCartanTestL1` controls the undifferentiated function in translated
exponential coordinates with polynomial loss in the inverse root gap.
The radial identity `compactCartanTestRadial` reduces arbitrary derivatives to derivatives of bounded
order on new tests, with control of their seminorms. This bounded order is
what makes a common power loss possible after integration by parts on cones.
Differentiating the cone averages then removes that loss one power at a time.

The mathematical sources are Wallach, *Real Reductive Groups I* (1988),
§§7.4.3–7.4.6, printed pp. 244–247, and §7.A.4.2, printed pp. 278–280.
The reduction uses squared dilation in the averaging argument and works
on the rho-cover.
