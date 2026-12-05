# Covariance of the cyclic induction factor over a finite algebra

Let \(L/K\) be a cyclic field extension of degree \(d\) in characteristic
zero, with generator \(\sigma\), and let \(B/K\) be a field extension. Put
\(E=B\otimes_K L\) and \(\tau=1\otimes\sigma\). Use a \(B\)-basis of \(E\)
for the restriction \(\iota\) from \(\mathrm{GL}_m(E)\) to
\(\mathrm{GL}_{md}(B)\), and let \(S_k\) be the matrix over \(B\) for the
coordinatewise action of \(\tau^k\) on \(E^m\).

`algebraInductionTransferFactor` uses the square-root discriminant ratio
\[
  \frac{\sqrt{a_B(D_G(\iota\gamma))}}
       {\sqrt{a_B(N_{E/B}(D_H(\gamma)))}} .
\]
The parameter \(a_B:B\to\mathbf R\) is the absolute value in the local
application. The algebra norm in the upper term corresponds to the product
of the absolute values over the upper completions. The ratio is multiplied
by the value of \(\kappa:B^\times\to S^1\) at the scalar unit whose image in
\(E\) equals \(e_0\) times the ordered resultant product of the characteristic
polynomials of the conjugates of \(\gamma\). The phase is zero when there is
no such unit. The field specialization with the residue-normalized absolute
value agrees with `inductionTransferFactor`.

`cyclicInductionAlgebraFactorCovariance` gives
\[
  \Delta(\tau^k(\gamma))=\kappa(\det S_k^{-1})\,\Delta(\gamma)
\]
for any \(a_B\), \(e_0\in E\), and \(\gamma\in\mathrm{GL}_m(E)\). This
extends the conjugation calculation of Henniart–Herb, *Automorphic induction
for GL(n) (over local nonarchimedean fields)*, 1995, §§4.3–4.4 (pp. 148–149)
and §8.12 (p. 178), to the completion algebras of §§7.4–7.5 (pp. 165–166).

The proof uses conjugation invariance for the lower discriminant and
invariance of the norm under \(\tau\) for the upper discriminant. Rotation
of the resultant list reverses \(d-1\) pairs. Each reversal contributes
\((-1)^{m^2}=(-1)^m\), giving the sign \((-1)^{m(d-1)}\) for one generator
step. Multiplication by this scalar unit transports the unit condition for
the phase in both directions. The determinant over \(K\) of \(\sigma\) is
\((-1)^{d-1}\), which extends to \(B\) by determinant base change. Taking
powers and the product over the \(m\) coordinates gives the same sign as the
resultant calculation. The sign is its own inverse, giving the covariance
with \(S_k^{-1}\).
