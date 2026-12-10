# Constant Haar integral of a row-frame cutoff

`RowFrameCutoffAverageFor` gives a smooth compact cutoff and a positive constant \(C\). For every full-rank rectangle \(Y\), the function \(A\mapsto\phi(AY)\) is integrable over the group of invertible square matrices of the row size. Its integral is \(C\) for any specified Haar measure that is also right invariant.

For the standard frame \(Y_0=[0,I]\), the map \(A\mapsto AY_0\) is a closed embedding of square matrices and its preimage of the cutoff support consists of units. Thus the group function has compact support. Its integral is positive because it is nonnegative, continuous, and equals one at the identity. Write a general frame as \(Y=A_0Y_0k\) using `exists_trailingBlockRows_unitary`. Right-unitary invariance of the cutoff removes \(k\), and right invariance of the group measure removes \(A_0\).
