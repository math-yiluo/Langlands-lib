# Conjugation of the star map and the Hecke orbital identity

The sign in the star map of Kazhdan and Patterson, *Towards a generalized
Shimura correspondence* (1986), Theorem 2.1 (v), uses the characteristic
polynomial and the determinant of the derivation \(X \mapsto gX + Xg^{\mathsf T}\)
on skew-symmetric matrices. Strictly upper-triangular entries give coordinates
for this space when two is invertible. The map `kpSkewCongruence A` reconstructs
a skew-symmetric matrix from these entries, applies \(X \mapsto AXA^{\mathsf T}\),
and takes the strictly upper-triangular entries of the result. For invertible
\(A\), the map intertwines the derivations for conjugate elements and gives
equality of their determinants.

The determinant correction in `kpTwistedStarMap` is also invariant under
conjugation. Taking the \(n\)-th power of any lift yields the same element
because the kernel is central and killed by \(n\). Together these facts give
equivariance of the corrected star map under conjugation by a section value.

On the quotient for conjugation by \(x^{-1}\), a representative \(g\) maps to
\(x^{-1}g\). This carries the ordinary and covered orbit functions to the same
integrands at the original representative. The quotient homeomorphism
commutes with right translation and its pushforward preserves regularity
and right invariance of the measure. The Weyl factors at both \(\xi\) and
\(\xi^n\) are conjugation invariant. This transports the split unit calculation
to every element diagonalizable over \(F\) with regular semisimple \(n\)-th
power, giving the split-torus case of Corollary 5.4.
