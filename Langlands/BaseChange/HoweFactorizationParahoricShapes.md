# Parahoric block sizes in a Howe factorization

Let \(K/F\) be a finite extension of \(p\)-adic fields and \(E/F\) an
unramified Galois subextension of degree \(r\). For another intermediate
field \(D\), write \(e\) and \(f\) for the ramification index and residue
degree of \(D/F\). Put \(m=[K:E]\), \(r'=[ED:D]\), \(m'=[K:ED]\) and
\(f'=f/\gcd(r,f)\).

`howeFactorizationParahoricShapes` proves
\[
 e\,r(m/e)=[K:F],\qquad r'm'=[K:D],\qquad f'm'=m/e.
\]
If \(ea=md\) for integers \(a,d\), the rotation exponent \(d\,r(m/e)\)
is \(ra\). For a block shape \(\alpha\) of size \(m/e\),
`scaleBlockShape` multiplies each part by \(r\) to give a shape of size
\(r(m/e)\) for repetition \(e\) times. The condition \(f\mid r\alpha_i\)
for every block is equivalent to \(f'\mid\alpha_i\) for every block.
In that case \(\alpha_i'=\alpha_i/f'\) has total size \(m'\), and the
blocks obtained by dividing the parts of \(r\alpha\) by \(f\) are the
parts of \(r'\alpha'\), in order.

The proof uses `howeFactorizationCompositumArithmetic` for the
compositum degree, converting the residue degree to that of the
integral closure via `padicSubfieldResidueDegree`. Cancelling
\(\gcd(r,f)\) gives \(rf'=fr'\) and the coprimality of \(r'\) and \(f'\).
The two tower degree formulas and \(ef=[D:F]\) then give
\(m=ef'm'\). For each part, cancelling the same gcd and using
coprimality yields the divisibility equivalence. The proof constructs
the quotient shape by exact division and uses \(rf'=fr'\) again to
identify the divided blocks.

These are the block and exponent identities used when applying VI 4
(printed pp. 885–886) to the tests indexed in VII 1–2 (printed
pp. 886–887) of J.-L. Waldspurger, *Sur les intégrales orbitales
tordues sur les groupes linéaires – un lemme fondamental*.
