# The norm character in a Howe factorization

Let \(K/F\) be a finite extension of \(p\)-adic fields, let \(E/F\) be
an unramified Galois subextension, and let \(D\) be an intermediate field.
If \(\kappa\) is a circle-valued character
of \(F^\times\) with kernel \(N_{E/F}(E^\times)\), then
\(\kappa\circ N_{D/F}\) has kernel \(N_{ED/D}((ED)^\times)\).

## Proof

Write \(r=[E:F]\) and \(f=f(D/F)\). The value of \(\kappa\) on a
uniformizer of \(F\) has order \(r\), and its value on \(y\in F^\times\)
is the power given by \(\operatorname{ord}_F(y)\). Since the
norm from \(D\) to \(F\) multiplies normalized orders by \(f\), the
pulled-back character takes the value \((\kappa(\varpi_F)^f)^{\operatorname{ord}_D(x)}\)
on \(x\in D^\times\).

The order of \(\kappa(\varpi_F)^f\) is \(r/\gcd(r,f)\).
The compositum degree formula identifies this order with \([ED:D]\).
The proof rewrites membership in the pulled-back kernel as divisibility
of \(\operatorname{ord}_D(x)\) by this degree. Since \(ED/D\) is
unramified, the norm membership criterion gives the claimed equality.

## Source

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, VII 1–2, printed pp. 886–887. The
kernel calculation justifies the use of \(\kappa\circ N_{D/F}\) as the
character for the descended unramified extension in VII 2.
