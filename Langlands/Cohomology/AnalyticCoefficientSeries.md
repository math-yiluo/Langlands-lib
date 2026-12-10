# Analytic sums for matrix transfer equations

`exists_coefficients_eq_transfer` solves a transfer equation for columns of scalar analytic sections on a countable increasing sequence of opens. At stage \(n\), the transfer matrix \(T_n\) acts after restriction from the next open. Its row sums of absolute values are bounded by \(B_n\), and the weights satisfy \(B_n w_{n+1} = w_n\). The error column \(v_n\) is bounded entrywise by \(2^{-n}w_{n+1}\).

The proof starts with \(T_n v_n\) and forms the successive terms by restricting a term from the next open and multiplying by \(T_n\). The row-sum bound gives the entrywise estimate \(2^{-(n+k)}w_n\) for the term at index \(k\). The pointwise sums define analytic sections. On a smaller ball in each coordinate open, the Cauchy estimate gives summable bounds for the derivatives, so differentiation of the series gives a complex derivative for its sum.

Separating the first term and distributing matrix multiplication over the sum gives \(c_n = T_n(v_n + c_{n+1}|_{A_n})\). This is the scalar coefficient calculation used to sum successive corrections in `ComplexChartSectionsDifference`.
