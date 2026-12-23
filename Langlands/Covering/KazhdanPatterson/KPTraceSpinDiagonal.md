# Diagonal lifts in the real spin cover

`realSpinDiagonalLift` uses the normalized Bruhat section on diagonal
matrices and transports it to the real spin cover. Its product law is
the torus pairing by `realSpinBruhatKPCocycle_diagonal`. In particular,
the square of the lift of a diagonal involution with entries \(t\) is
the central element given by the pairing of \(t\) with itself.

In rank two, write \(H\) for the real quadratic Hilbert symbol. The lifts
of \(-I\) and \(\operatorname{diag}(-1,1)\) have squares \(H(-1,-1)\)
and \(H(-1,-1)^c\), respectively, viewed in the central kernel.
The first value comes from the unique strictly upper pair of indices,
and the second comes from the determinant term.

`realSpin_principal_square` applies `PolarSection.lift_square_sign` with
these two lifts. For a real two by two invertible matrix \(x\) of nonzero
trace it gives
\[
  \sigma(x^2)=\operatorname{realSignedSquare}(c,b,x),
  \qquad
  b=\begin{cases}
     -1 & \det x>0\ \text{and}\ \operatorname{tr}x<0,\\
      1 & \text{otherwise}.
    \end{cases}
\]
Indeed the inverse determinant correction equals the determinant term
because the Hilbert symbol takes values of exponent two. The remaining
factor is the square of the lift of \(-I\) exactly in the indicated
negative-trace case.
