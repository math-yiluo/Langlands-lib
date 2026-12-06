# The row stabilizer in a unitary group

The map `firstUnitary` embeds \(U(n)\) into \(U(n+1)\) by placing \(1\) on the first coordinate and the smaller unitary matrix on the other coordinates. Its image is the stabilizer of the first row of the identity. To see the reverse inclusion, a matrix with this row has the corresponding first column by the unitary identity \(UU^*=1\), and its remaining diagonal block is unitary.

The Lie map `firstBlockLie` places \(0\) on the first coordinate. The entrywise tangent theorem follows by differentiating the constant and variable blocks separately.
