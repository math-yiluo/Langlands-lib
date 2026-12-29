# Integral points of the auxiliary extension

`AuxiliaryLevelStatement` gives the support comparison used in
Waldspurger, *L’endoscopie tordue n’est pas si tordue*, manuscript of
15 May 2006, §5.1, p. 54, immediately before (2). The assertion
about support is expressed pointwise by nonvanishing.

Write \(Z \xrightarrow{i} J \xrightarrow{\pi} H\) for the auxiliary
extension, \(L\) for the level in \(J(F)\) and \(K\) for the integral
points in \(H(F)\). Use the three reductive models and compatible
morphisms of `TargetHyperspecial`. Assume that the integral inclusion
of the central group is closed and that the integral projection is an
fppf quotient by its image functor. These are hypotheses on the models
over the valuation ring, beyond the exactness on the generic fibre.

The conclusions are \(\pi(L)=K\), \(i^{-1}(L)=Z(\mathcal O_F)\)
and triviality of `S.χ` on \(Z(\mathcal O_F)\). For every `Actions V`,
the auxiliary unit is nonzero at \(x\) exactly when \(\pi(x)\in K\).

This formulation derives the support assertion from integral lifting
for a smooth connected kernel over the complete valuation ring with
finite residue field. The central intersection uses properness of the
closed inclusion. The character condition and support then follow
from the auxiliary level axioms and exactness on rational points.
The actual value on this support in terms of an extending character
is a separate assertion in `AuxiliaryReductionStatement`.
