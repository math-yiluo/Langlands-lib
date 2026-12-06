# Minimal elements in the coordinates of subfield orbital descent

Let \(L/F\) be a finite extension of p-adic fields and \(\delta\) a
nonzero element minimal over \(F\). Fix a uniformizer \(\pi\) of \(F\).
Write \(e=e(L/F)\) and \(d=\operatorname{ord}_L(\delta)\).
The descent data consist of a uniformizer \(\varpi\) of \(L\) and
integer units \(b,a\) such that \(\delta=b\varpi^d\), the unit
\(a=\delta^e\pi^{-d}\) has residue generating the residue field of \(L\),
and \(\gcd(d,e)=1\). When \([L:F]<p\), the ramification index is coprime
to \(p\). `PadicMinimalElementParahoricDataStatement` expresses residue
generation as an algebra equality over the integers of \(F\).

## Proof

Taking canonical orders in a uniformizer decomposition identifies its
exponent with \(d\). In the expression \(\delta^e\pi^{-d}\), the two
uniformizer exponents cancel, which gives the unit \(a\). Minimality
supplies the residue generator for a base uniformizer \(\pi_0\).
Replacing \(\pi_0\) by \(\pi\) multiplies the normalized element by a
base integer unit, so its residue generates the same field.
The comparison of the normalized orders gives \(\gcd(d,e)=1\).
The degree tower over \(\mathbf Q_p\) identifies the degree of the
embedding with \([L:F]\) for the given algebra structure. The relative
ramification and residue degree formula then gives \(e\mid[L:F]\),
so the ramification index is coprime to \(p\) when the degree is
smaller than \(p\).

## Sources

- J.-L. Waldspurger, *Sur les intégrales orbitales tordues sur les groupes
  linéaires : un lemme fondamental*, VI 2–4, printed pp. 883–886. The
  normalized element is the one in the cuspidality condition of VI 2.
- C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact
  open subgroups*, definition (1.4.14), printed p. 41.
