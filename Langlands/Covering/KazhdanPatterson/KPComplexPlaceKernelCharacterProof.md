# Proof that the Steinberg kernel homomorphism at a complex place is trivial

`kpComplexPlaceKernelCharacter` proves
`KPComplexPlaceKernelCharacterStatement`. Let \(K\) be a number field
containing a primitive \(n\)-th root of unity, with \(n>0\), let \(w\)
be a complex place, and assume that the kernel of the type \(A_r\)
Steinberg projection onto \(\mathrm{SL}_{r+1}(K_w)\) is central. A
homomorphism \(\rho\) from this kernel to \(\mu_n(K)\) that sends each
torus defect \(c_\alpha(a,b)\) to \(H(a,b)^{-1}\), where \(H\) is the
arithmetic place pairing `kpNumberFieldPlacePairing` at \(w\) or the
source Hilbert pairing `WeilHilbertSymbol.kpNumberFieldPlacePairing`
at \(w\), is the trivial homomorphism.

The proof has three steps.

1. The pairing is trivial: `kpNumberFieldPlacePairing_of_isComplex`
   and `WeilHilbertSymbol.kpNumberFieldPlacePairing_of_isComplex`, in
   `Langlands.Covering.KazhdanPatterson.KPComplexPlaceLocalCover`, give
   \(H=1\) in either convention. Hence \(\rho\) sends every torus
   defect to \(1^{-1}=1\).
2. The exponent hypotheses hold for \(e=n\). The completion \(K_w\) has
   characteristic zero, because the algebra map \(K\to K_w\) is
   injective (`charZero_of_injective_algebraMap`), so \(n\ne 0\) in
   \(K_w\). Every element \(\zeta\) of `rootsOfUnity n K` satisfies
   \(\zeta^n=1\) by `mem_rootsOfUnity`.
3. `steinbergKernelCharacter_eq_one_of_defects`, in
   `Langlands.Covering.KazhdanPatterson.SteinbergKernelCharacter`,
   states that a homomorphism from the central Steinberg kernel to a
   commutative group of exponent dividing \(e\), with \(e\ne 0\) in the
   field, that kills all torus defects is trivial. It gives
   \(\rho(z)=1\) for every \(z\) in the kernel, and `MonoidHom.ext`
   concludes \(\rho=1\).

The mathematical input from the source is the remark that over
\(F=\mathbb C\) the Hilbert symbol is trivial and the cover is trivial:
D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math.
IHÉS 59 (1984), §0.1, p. 42 (PDF p. 9). The coefficients are the
common group \(\mu_n(K)\), with which §0.2, p. 49 (PDF p. 16),
identifies each local group of \(n\)-th roots of unity. The source
argues on the cover; the Lean proof argues on the Steinberg kernel,
through the criterion of step 3.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
