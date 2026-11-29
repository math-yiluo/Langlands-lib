# Taylor coefficient operators for real block multipliers

Fix the source and target real standard modules and the adjacent positions of a
scalar Fourier multiplier. Assume its block Frobenius data hold throughout a
neighborhood of a complex parameter \(c\). Assume the parameter derivatives at
\(c\) have polynomial growth in the absolute integer mode, with a common
exponent and a constant for each derivative order.

`RealBlockMultiplierTaylorExtensionStatement` gives a continuous complex-linear
operator between the genuine smooth carriers for each Taylor order \(m\). On
compact-finite vectors it agrees with the block Frobenius map for the \(m\)-th
parameter derivative of the symbol, divided by \(m!\).

The equality that expresses symmetry and each equality that expresses vanishing
on the target window hold near \(c\). Differentiating them preserves these two
fields of the block Frobenius data. The other fields depend only on the fixed
lists and positions. The estimate
\[
  |j|+1\le 2\max(1,|j|)
\]
puts the derivative estimates in the form used by the compact differential
extension of a block Frobenius map. Apply that extension to each coefficient.
This constructs individual coefficient operators for the finite jets used in
Casselman's deformation argument.
