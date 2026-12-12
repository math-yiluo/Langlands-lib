# Integral multiplication coordinates over isomorphic lower fields

Let \(B,C,A\) be finite extensions of \(\mathbb Q_p\), with maps
\(B\to A\) and \(C\to A\). Let \(e:B\simeq C\) be a
\(\mathbb Q_p\)-algebra isomorphism that commutes with the maps into \(A\).
Given a \(B\)-basis \(b\) of \(A\), `basisWithEquivalentCoefficients`
uses the corresponding \(C\)-basis \(c\) with the same basis vectors.
Mathlib's `Module.Basis.mapCoeffs` sends each coordinate in \(b\) to its
image under \(e\).

`howeFactorizationIntegralBasisTransport` shows that \(b\) detects
integrality of all elements by their coordinates exactly when \(c\)
does. The isomorphism preserves the canonical norm and hence membership
in the canonical integer rings. For any unit \(a\in A^\times\), the
matrix of multiplication by \(a\) in \(c\) is the entrywise image
under \(e\) of its matrix in \(b\). Each matrix column consists of
the coordinates of \(a\) times the corresponding basis vector.

This identifies integral coordinates for the common lower inducing
field when the twisted and ordinary Howe recurrences are compared.
[Waldspurger (1991), §VII.2 and §VIII.1](https://doi.org/10.4153/CJM-1991-049-5)
