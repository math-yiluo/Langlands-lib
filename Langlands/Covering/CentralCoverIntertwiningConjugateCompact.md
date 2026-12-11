# Intertwining operators at conjugate Iwasawa compacts

Let \(K'=\pi(b)^{-1}K\pi(b)\), and let
\(\psi(e)=\phi(eb^{-1})\). `coverIntertwiningConjugateCompact` proves
\[
M_K(w,\lambda)\phi(e)=
  m_{P,K'}(\pi b)^{-\lambda}\,
  m_{Q,K'}(\pi b)^{w\lambda}\,
  M_{K'}(w,\lambda)\psi(eb).
\]
The two parabolics and the lift of the target unipotent radical are fixed.

The proof applies `IsIwasawaCompact.heightPower_mul_conjInv` in the
integrand and uses associativity to cancel the right translation of
\(\psi\). The source height at \(\pi b\) is then constant over the
quotient and comes out of the unchanged integral. The same height formula
at the target parabolic accounts for the normalization by \(-w\lambda\).
Inverting both scalar factors uses the nonvanishing of the complex exponential.
