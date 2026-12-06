# Real rank-one moments

For \(p\) a nonnegative integer and \(d\) a complex number, `moment p d` is the integral of
\(y^p(1+y^2)^d\) over the real line. These monomials occur when the real elementary
intertwining integral is written in the cotangent coordinate and a compact Fourier mode
is expanded as a polynomial. The calculation uses the real rank-one Gamma factors in
G. I. Olshanskii, *Intertwining operators and complementary series in the class of
representations induced from parabolic subgroups of GL(n) over a locally compact
division algebra*, §5, printed pp. 252–254.

The integrability estimate uses \(|y|\le\sqrt{1+y^2}\) and the existing integrability
result for \((1+y^2)^d\). For the even moments, the zeroth case is
`PartialSqIntegral.lineIntegral_mul_Gamma`. To increase the degree by two, the proof
writes the extra factor \(y^2\) as \((1+y^2)-1\), subtracts the two moments at consecutive
exponents, and uses the Gamma recurrence. For \(\operatorname{Re}(d)+j<-1/2\), the result is
\[
  \Gamma(-d)\int_{\mathbb R} y^{2j}(1+y^2)^d\,dy
  =\Gamma(j+1/2)\Gamma(-d-j-1/2).
\]
After multiplication by the reciprocal Gamma factor at \(-d-j-1/2\), the even moment
therefore has an entire continuation given by \(\Gamma(j+1/2)/\Gamma(-d)\).

For \(d=-(u+m+1)/2\) and \(2j\le m\), the argument \(-d-j-1/2\) differs from
\((u+(m\bmod 2))/2\) by the nonnegative integer \(\lfloor m/2\rfloor-j\). The Gamma
recurrence replaces the resulting ratio by an ascending Pochhammer polynomial. Odd
moments vanish under \(y\mapsto-y\). Thus every chart moment of degree at most \(m\),
initially defined for \(\operatorname{Re}(u)>0\), has an entire continuation after
multiplication by \(1/(\Gamma(u/2)\Gamma((u+1)/2))\), independent of \(m\). This
regularizing factor is entire and nonzero when \(\operatorname{Re}(u)\) lies outside
the integers. Finite sums give the result for a polynomial of degree at most \(m\),
including \((y+a)^m\) by the binomial theorem.
