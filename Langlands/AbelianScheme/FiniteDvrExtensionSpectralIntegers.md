# Finite DVR extensions and spectral integers

Let \(K\) be a complete nontrivially valued nonarchimedean field whose integer
ring is a discrete valuation ring. Let \(L/K\) be algebraic, and let \(E\) be a
finite DVR extension of the spectral integers of \(L\). Suppose the induced
extension \(M/K\), where \(M\) is the fraction field of \(E\), is finite separable.
`FiniteDvrExtension.spectralIntegersEquiv` identifies the ring of \(E\) with the
spectral integers of \(M\). The isomorphism sends an element to its image in
\(M\).

Every spectral integer of \(M\) is integral over the integers of \(K\). The
commuting fraction field maps make it integral over the ring of \(E\), so
integral closedness puts it in the adic valuation subring of \(M\) defined by
\(E\). This adic ring is therefore a coarsening of the spectral valuation ring.
The adic valuation is nontrivial, so the corresponding prime of the spectral
ring is nonzero. The spectral ring is a discrete valuation ring, so its unique
nonzero prime is maximal, and localization at that prime recovers the ring
itself. The adic and spectral valuation subrings are thus equal.
