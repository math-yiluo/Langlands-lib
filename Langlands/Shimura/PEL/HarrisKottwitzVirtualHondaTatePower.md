# A Weil power for a regular virtual reference

`VirtualReferencePowerStatement` takes the Harris signature charts, the
division hypothesis and `VirtualReferenceConditions` for a rational
similitude with underlying element \(g\) and period \(r\). In the field
\(M=K[g]\) over the CM centre it asks for a positive \(s\) and a
factorization \(g^s=\pi t\) into nonzero elements. The element \(\pi\)
is integral over \(\mathbf Z\), has product \(p^{rs}\) with its image
under the restricted involution, and maps to an `IsWeilQNumber` for
\(p^{rs}\) under each complex embedding. The factor \(t\) has value one
at all finite places above \(p\) in multiplicative notation. A single
natural number coprime to \(p\) clears the denominators of both \(t\)
and \(t^{-1}\).

This is the arithmetic part of the virtual Frobenius construction in
R. Kottwitz, *Points on some Shimura varieties over finite fields*, JAMS 5
(1992), proof of Lemma 10.12, pp. 408–409, especially (1)–(3) on p. 409,
with the root conditions from p. 438. It uses the larger field \(K[g]\)
for the conjugation and divisor arguments of `VirtualWeilAdjustmentStatement`.
The denominator records the integrality needed for the action at \(p\).
Realizing the power by an abelian variety and passing back to period \(r\)
are separate steps.

`kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
