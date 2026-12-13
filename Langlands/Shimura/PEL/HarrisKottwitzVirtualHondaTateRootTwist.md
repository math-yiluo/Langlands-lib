# Returning to the original period in the complex spectrum

`VirtualRootTwistStatement` is an arithmetic variant of the power step
in Kottwitz, *Points on some Shimura varieties over finite fields*, JAMS 5
(1992), proof of Lemma 10.12, pp. 408–409. For a nonzero complex \(z\)
write \(z^s=\pi t\) with \(s>0\), \(\pi\) an integral Weil number for
\(p^{rs}\), and a common prime-to-\(p\) denominator for \(t,t^{-1}\).
These hypotheses arise by taking an embedding in `VirtualReferencePowerStatement`.

The statement asks for a factorization \(z=\alpha\beta\) into respective
\(s\)-th roots of \(\pi,t\), with \(\alpha\) an integral Weil number for
\(p^r\). It also asks for an invertible matrix over \(\mathbf Z_{(p)}\)
with a nonzero complex row eigenvector of eigenvalue \(\beta\), using the
inclusion through \(\mathbf Q\).

The idea is to apply ordinary Honda–Tate at the given period to the root
\(\alpha\). Multiplication by \(\beta\) on a suitable lattice supplies the
extra eigenvalue when twisting a power of an abelian variety. This statement
concerns the scalar and matrix data only. It leaves the construction of the
virtual object and the extraction of the desired summand separate.

`kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
