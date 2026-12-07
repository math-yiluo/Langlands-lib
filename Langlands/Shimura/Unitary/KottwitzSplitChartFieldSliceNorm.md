# The norm of a fixed-algebra slice point

If \(v\) belongs to the twisted stabilizer of \(\delta\), twisted
conjugation of each partial cyclic norm gives
\(v N_k(\delta)=N_k(\delta)\sigma^k(v)\). Using this equality in the
ordered product for the next partial norm shows that
\(N_l(v\delta)=v^l N_l(\delta)\)
(`cyclicNorm_mul_left_of_sigmaCentralizer`).

`fieldSliceNorm z u` is the zeroth field coordinate of the cyclic norm of the
tensor slice point `fieldSliceLift z u`, taken over the full tensor cycle of
length `(tailLength + 1) * degree`. For `fieldSliceLift`, the ordered product
is the original ordered product multiplied on the left by the fixed-algebra
unit, and that unit is in its twisted stabilizer. The norm in the zeroth
tensor coordinate is the cyclic norm of the ordered product, so
`fieldSliceNorm_eq` shows that it is the original field norm multiplied by the
unit raised to the field degree.
