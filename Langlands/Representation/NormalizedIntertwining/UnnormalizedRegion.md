# The inversion cone lies in the decay region

`rootValue_betaChar` computes the root value of the spherical majorant
at a block parameter. If an inverted coordinate pair belongs to blocks
\(i,j\), this value is a positive constant times
\(\exp(-\operatorname{Re}(s_i-s_j)\log q)\), where \(q\) is the residue
cardinality. The constant includes the half-modulus and the factors
introduced by the majorant. Every root tested by the decay condition
has an inverted block pair.

`exists_forall_mem_decayRegion` takes a real bound dominating the
finitely many logarithmic thresholds for these root values. When all
inverted block differences exceed this bound, every required root
value is less than one. This is the cone of
[the unnormalized existence statement](UnnormalizedExistence.md).
