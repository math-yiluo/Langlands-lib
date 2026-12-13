# The ordered norm on a virtual lattice

`KottwitzPointCount.VirtualLatticeNormStatement` concerns a Kottwitz triple
and a Frobenius extension of degree \(r\) with coefficient field \(J\).
Write \(V=J\otimes_{\mathbf Q} A\), \(\sigma\) for arithmetic Frobenius and
\(N=\delta\sigma(\delta)\cdots\sigma^{r-1}(\delta)\) for the ordered norm,
viewed as an element of \(V\) via the unit component. Then
\(\Phi^r(x)N=x\) for all \(x\in V\). If `HasVirtualLattice` holds,
there is a monic polynomial over `virtualIntegers U` vanishing at \(N\)
under the scalar map to \(V\).

This is the lattice step in R. Kottwitz, *Points on some Shimura varieties
over finite fields*, JAMS 5 (1992), proof of Lemma 18.1, printed p. 438,
condition (3) and the first condition on roots. The convention in
`HarrisKottwitzRegularVirtualOccurrence` sends a group element to its
inverse in the opposite algebra. Thus \(\Phi(x)=\sigma(x)\delta^{-1}\),
and the inverse norm operator preserving the lattice in the paper is right
multiplication by \(N\) here. The polynomial formulation isolates the
consequence of finite generation and full span before transporting along
geometric conjugacy.

Source `kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
