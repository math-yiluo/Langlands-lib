# From the separating weights to the Shahidi product

The inversion decomposition of AGIKMS v3 §2.3 groups dual weights by
maximal steps. `WeylWeights.wallGamma_shahidi` computes the resulting
coefficient for the original lift \(a\) at every parameter \(z\). In the
notation of `WeightGrades` and `WallGamma` the formula is

\[
 \lambda(W)^{-1}\Gamma_{D,a^{-1}Pa}(z)
   =\prod_{r\in l} C_r(z).
\]

Here \(\lambda(W)\) is `W.line.weyl x.lam` from the reduced inversion
fields. The right side uses `x.grades` for the actual ground-field pairs.
This is an identity of the specified complex representatives of the
factors. Applications at a singular parameter use their punctured germs.

`PairAssembly.atFrobenius` equips a choice of geometric Frobenius with
the fixed character, self-dual measure, reciprocity and local constants.
`Grade.dual` dualizes the finite direct sum of weight spaces and negates
each shift. Thus `Grade.gamma` applies the existing Euler calculation
both at the original argument and at the reflected argument \(1-s\).
The full epsilon calculation includes the quotient correction. All three
comparisons allow the Frobenius chosen for the grade to differ from the
one chosen for the weights.

`Groups.gamma` treats an exchange as an induced tensor grade. A sign
change concatenates the tensor grade at \(s\) with the second grade at
\(2s\). The frame identifies the nilradical difference with the inverted
weights. The order permutation partitions their product into these lists,
and the decomposition of the reduced fields gives the product of the Weyl
constants. This proves the displayed identity without dividing by an Euler
value in a cancellation argument.

The comparison uses the same additive character in the gamma factors
and in the Weyl constant. An identification with independently specified
local coefficients still requires the pinning and local-factor comparisons
of the application, in particular the appropriate character convention
from revised §2.6.
