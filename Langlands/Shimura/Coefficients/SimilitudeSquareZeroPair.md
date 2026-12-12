# Opposite square-zero directions in similitude groups

`SquareZeroPair` consists of anti-invariant square-zero elements \(X,Y\) with \(XYX=X\) and \(YXY=Y\). The orthogonal idempotents \(P=XY\) and \(Q=YX\) are exchanged by the involution. The similitude `SquareZeroPair.idempotentPoint` acts by \(u\) and \(u^{-1}\) on their summands.

Write \(U(s)=1+sX\) and \(L(s)=1+sY\). With \(w(u)=U(u)L(-u^{-1})U(u)\), the paired torus point sends \(w(1)\) to \(w(u)\) by left multiplication. Conjugation by \(w(1)\) sends \(U(-s)\) to \(L(s)\). These identities follow by multiplying in the algebra using the relations of the pair. Thus any representation trivial on \(U\) is trivial on the paired torus.

In characteristic zero, triviality on \(U(1)\) implies triviality on \(U\). Every nonnegative integral parameter gives a power of \(U(1)\). Each coefficient of the action on the polynomial curve is therefore constant on an infinite set. The equality of coefficient polynomials and the separation of vectors by linear functionals give `AlgebraicRepresentation.act_squareZeroPoint_eq_one_of_act_one`. Applying the paired torus calculation gives `SquareZeroPair.act_idempotentPoint_eq_one_of_act_upper_one`.
