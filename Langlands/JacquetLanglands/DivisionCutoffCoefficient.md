# Cut-off inverse coefficients on division units

Let \(F\) be a nonarchimedean local field with normalized additive order
\(\operatorname{ord}_F\), and let \(D\) be a finite-dimensional division
\(F\)-algebra with its module topology. Given a smooth complex representation
\(\rho\) of \(D^\times\), a vector \(v\), and a smooth dual functional \(\ell\),
`DivisionCutoff.cutoff` takes the value \(\ell(\rho(x^{-1})v)\) on
\(0 \le \operatorname{ord}_F(\det_F L_x) < [D:F]\) and is zero elsewhere.
Here \(L_x\) is left multiplication by \(x\) on \(D\). A scalar uniformizer
of order one translates the order of this determinant by \([D:F]\).

If \(D\) is central over \(F\) with reduced degree \(n\), the regular-norm
order on \(D^\times\) is \(n\) times the determinant order of a corresponding
regular element of \(\mathrm{GL}_n(F)\). This follows from the common
characteristic polynomial and the power relation between the regular and
reduced norms. Since \([D:F]=n^2\), the division interval agrees with the
split cutoff \(0 \le \operatorname{ord}_F(\det g) < n\) on corresponding
elements.

To prove compactness of each finite union of order fibers, choose a compact
set of representatives up to a scalar. Only finitely many orders of scalars
can place a representative in the prescribed order set. Each scalar order
fiber is a translate of the compact scalar units. This bounds the original
fiber by a compact set, and local constancy of the order makes it closed.
Local constancy of a smooth inverse coefficient then gives a
Schwartz–Bruhat function.
