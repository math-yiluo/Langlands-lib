# Affine reconstruction from primitive covectors

For a finite locally free commutative group scheme \(T\) killed by a
power of \(p\) over a perfect field \(k\), let \(A\) be its coordinate
Hopf algebra and \(M\) its primitive Witt covector module. An algebra point
\(a:A\to B\) acts on \(M\) by applying \(a\) to each entry of each covector.
`pointEvaluation` is the resulting \(W(k)\)-linear map to the full
covectors over \(B\). It commutes with Frobenius and Verschiebung.

`HasAffinePointReconstruction` asserts that for every affine test
algebra of characteristic \(p\), every Witt-linear map to its covectors
commuting with both operators is evaluation at a unique algebra point
of \(T\). `PrimitiveAffinePointReconstructionStatement` makes this
assertion for all such finite \(T\) over \(k\).

This is the affine point side of the covector reconstruction in
Jean-Marc Fontaine, *Groupes p-divisibles sur les corps locaux*,
Astérisque 47–48 (1977), Chapter III, Proposition 1.2, pp. 128–129.
