# Borel constant-term detection for a finite sum of smooth forms

`KPBorelConstantTermFiniteSumDetectionStatement` says that a finite linear
combination of smooth metaplectic forms vanishes when each summand has vanishing
non-Borel cuspidal components and the combination of the Borel constant terms
vanishes.

At rank zero the Borel constant term is the original function. At positive rank
the combination is a smooth metaplectic form. The theorem
`borelConstantTerm_sum_mul` computes its Borel constant term using the compatible
unipotent splitting. Linearity of integration makes each non-Borel cuspidal
pairing the combination of the pairings of its summands. These are integrable and
zero by hypothesis. The result then follows from `kpBorelCuspidalSupportDetection`,
the smooth support-detection theorem.
