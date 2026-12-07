# The Steinberg kernel homomorphism at a complex place

Let \(K\) be a number field containing a primitive \(n\)-th root of
unity, where \(n>0\), and let \(w\) be a complex place. Assume the
kernel of the type \(A_r\) Steinberg projection onto
\(\mathrm{SL}_{r+1}(K_w)\) is central. Take a homomorphism \(\rho\)
from this kernel to \(\mu_n(K)\) and let \(H\) be either the arithmetic
place pairing or its inverse, the source Hilbert pairing. The torus
defect at a root \(\alpha\) and \(a,b\in K_w^\times\) is
\(h_\alpha(a)h_\alpha(b)h_\alpha(ab)^{-1}\) in the Steinberg group.
`KPComplexPlaceKernelCharacterStatement` asserts that if each such
defect has image \(H(a,b)^{-1}\), then \(\rho\) is the trivial
homomorphism. The hypothesis on defects is the complex-place instance
of the premise of `kpNumberFieldAdelicRationalLift` in the respective
convention.

The statement isolates the kernel calculation underlying the split
complex case of Kazhdan and Patterson, *Metaplectic forms*, §0.1,
p. 42 (PDF p. 9), for the common coefficient group of §0.2, p. 49
(PDF p. 16). The local pairing is trivial over \(\mathbb C\), so the
defect condition says that \(\rho\) sends every torus defect to one.
The finite-exponent kernel-character criterion
`steinbergKernelCharacter_eq_one_of_defects` applies with exponent \(n\),
since \(K_w\) has characteristic zero and \(\mu_n(K)\) has exponent
dividing \(n\). [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
