# Rotation-parahoric orbital comparison in a tame Howe factorization

Let \(K/F\) be a finite extension of \(p\)-adic fields with \([K:F]<p\).
Let \(E/F\) be an unramified Galois subextension and let \(\kappa\) have
kernel \(N_{E/F}(E^\times)\). Write \(\gamma=\delta y\), where \(\delta\)
is minimal over \(F\) in \(D=F(\delta)\) and \(y\) is a principal unit of
\(K\). Put \(M=ED\). Write \(e,f\) for the ramification index and residue
degree of \(D/F\), and set
\[
r=[E:F],\qquad m=[K:E],\qquad r'=[M:D],\qquad m'=[K:M],
\qquad f'=\frac{f}{\gcd(r,f)}.
\]
Let \(a\) be the order in \(E\) of the determinant of multiplication by
\(\gamma\) on \(K\).

`howeFactorizationRotationOrbitalRecurrence` chooses integral
\(F\)-coordinates on \(K\), by an integral change from any given
integral coordinates. For a block shape \(\alpha\) of size \(m/e\), the
upper test is the rotation coset for the \(e\)-fold repetition of
\(r\alpha\), with rotation exponent \(ra\).

- If \(f'\) fails to divide a part of \(\alpha\), the weighted orbital
  integral of a scalar multiple of the coset indicator vanishes.
- If all parts are divisible by \(f'\), their quotients give a shape
  \(\alpha'\) of size \(m'\). The lower test is the parahoric of shape
  \(r'\alpha'\) over \(D\), evaluated at multiplication by \(y\). The
  lower determinant weight is \(\kappa'=\kappa\circ N_{D/F}\), whose
  kernel is \(N_{M/D}(M^\times)\).

The equality in the divisible case uses both indicators divided by
their parahoric volumes, a separable upper characteristic polynomial,
and compatible quotient measures with equal transported centralizer
measures. The upper determinant weight is assumed trivial on the
centralizer and the upper integrand is assumed integrable. The
commutant basis used by the lower test identifies the integral
\(F\)-lattice with the standard integral \(D\)-lattice.

The determinant-order calculation gives \(ea=m\operatorname{ord}_D\delta\).
With \(s=r(m/e)\) this gives \(s\operatorname{ord}_D\delta=ra\), the
rotation exponent used by the parahoric descent. The block-size
calculation identifies divisibility of \(r\alpha\) by \(f\) with
divisibility of \(\alpha\) by \(f'\). It also identifies the parts of the
descended shape with the parts of \(r'\alpha'\) in order. The proof
applies `howeFactorizationIntegralOrbitalReduction` in these labels.
The determinant comparison through the commutant isomorphism changes
the character to \(\kappa'\) composed with the lower determinant.

This is the orbital-integral step in J.-L. Waldspurger, *Sur les
intégrales orbitales tordues pour les groupes linéaires : un lemme
fondamental*, VI 4 (printed pp. 885–886) and VII 1–2 (printed pp. 886–887).
