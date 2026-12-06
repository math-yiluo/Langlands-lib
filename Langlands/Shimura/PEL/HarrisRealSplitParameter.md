# The real split parameter for the Harris line stabilizer

The split generator at the place of signature \((r+1,1)\) has diagonal entries
\(1,0,\ldots,0,-1\) in the Witt basis. The basis change `wittBasis` sends it to
the sum of the two opposite matrix units linking the first and last coordinates.
This matrix is skew-adjoint for the signature form. Placing it at the
distinguished place and applying the inverse real matrix chart gives
`harrisRealSplitGenerator`. Its complexification is the actual Witt Lie
direction used by `HarrisActualWittCasimirEvaluationStatement`.

The exponential at real time \(t\) has multiplier one because the differential
of the multiplier vanishes on the generator. Conjugation commutes with the
matrix exponential, so the first Witt basis vector has eigenvalue \(e^t\) on
this exponential. That vector maps to the standard isotropic column and
therefore the exponential defines `harrisRealSplitPoint` in the line stabilizer.
The multiplier and line eigenvalue give relative logarithm \(t\). The formula
`harrisRealSplitPoint_twist` evaluates the relative induction character at this
point as \(\exp(st)\) for any complex \(s\).
