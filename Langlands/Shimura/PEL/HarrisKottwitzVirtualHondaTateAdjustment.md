# Adjusting the virtual generator to a Weil number

`VirtualWeilAdjustmentStatement` isolates the arithmetic step in the proof
of Kottwitz's Lemma 10.12. It uses a number field \(M\) with an automorphism
\(j\) acting as complex conjugation at each embedding. In the regular Harris
application the intended field is \(K[g]\), which already contains the CM
centre. One must show that ellipticity gives the stated conjugation property.

The finite valuations in Lean are multiplicative, with integral elements
of value at most one. For a prime \(p\), the test \(v(p)\ne1\) selects the
places above \(p\). At those places the hypotheses are integrality of \(g\)
and \(v(g j(g))=v(p)^r\). The latter follows in the application from the
similitude multiplier \(p^r c_0\) with \(c_0\) a \(p\)-unit. No condition on
integrality away from \(p\) is needed.

The statement asks for a positive \(s\) and \(g^s=\pi t\) in the same field.
Here \(\pi\) is integral over \(\mathbf Z\), has weight one for \(p^{rs}\),
satisfies \(\pi j(\pi)=p^{rs}\), and is a unit away from \(p\). The factor
\(t\) is a unit at every place above \(p\). The weight uses `IsWeilNumber`
from `WeilConjectures.ZetaLinearAlgebra.WeilNumbers`, so it tests all
embeddings of \(\mathbf Q[\pi]\). The statement allows an arbitrary such
field \(M\) because one can principalize a multiple of the part of the
divisor of \(g\) above \(p\) and use the quotient of a generator by its
conjugate. The result concerns period \(rs\). Recovering period \(r\) via
restriction of scalars and the factor selected by \(g\) is a separate step.

This formulation derives from R. Kottwitz, *Points on some Shimura varieties
over finite fields*, JAMS 5 (1992), proof of Lemma 10.12, printed pp. 408–409,
especially (1)–(3) on p. 409, and the first condition on the roots on p. 438.
`kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
