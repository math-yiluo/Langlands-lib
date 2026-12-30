# From principal stabilizers to adelic orbital integrals

`lieOrbital` works in the norm-one group \(H\). In adelic coordinates
the orbit map is multiplication of a fixed rational row by the continuous
adjoint matrix. The stabilizer \(C\) is its closed fiber over the initial
row, since adelic coordinates separate vectors and the adeles are Hausdorff.
Naturality of the Lie coordinates gives injectivity on diagonal vectors
from injectivity on scalars. Naturality of the adjoint action then
identifies \(G(k)\cap C\) with the principal stabilizer \(L\).

The norm-one Haar measure is right invariant by
`normOneHaarRightInvariant`. If \(C\) is commutative, its Haar measure
is also right invariant. The copy of \(L\) in \(C\) is discrete, so
counting measure is Haar there. Applying `compatibleMeasureExists`
twice gives the two quotient measures with the same intermediate Haar
measure.

For any compatible choice, the summand is continuous by the row formula
and continuity of the Schwartz–Bruhat test. It is left \(C\)-invariant
because \(c^{-1}\) fixes the diagonal vector for \(c\in C\).
`LeftCosetSpace.haarQuotientMeasure_isCompatible` supplies compatibility
for the discrete quotient \(L\backslash H\). Now `orbitCovolume` gives
finiteness of the mass of \(L\backslash C\) on a contributing orbit,
integrability on \(C\backslash H\), and the integral formula.
