# Shahidi's generic coefficient identity for a cuspidal pair: proof

Module `Langlands.Global.Factors.CuspidalPairEisensteinCoefficientProof`.

## Statement proved

`Langlands.Global.cuspidalPairEisensteinCoefficient :
CuspidalPairEisensteinCoefficientStatement.{u, uQ}` proves the Library statement
`Langlands.Global.CuspidalPairEisensteinCoefficientStatement` of
[CuspidalPairEisensteinCoefficientStatement](CuspidalPairEisensteinCoefficientStatement.md).
The statement and its universes `u` (the number field) and `uQ` (the spectral presentations)
are unchanged.

Take a number field \(F\) with compact `AdeleQuotient F` and two actual cuspidal realizations
`T`, `T'` of \(\mathrm{GL}_{r+1}\) and \(\mathrm{GL}_{t+1}\) with unitary central characters.
Take spectral presentations `P` of `T` and `P'` of `T'`, a finite set \(S\) of finite places
containing both exceptional sets, and a standard additive character \(\psi\). The theorem
gives **one** finite set \(S_0\supseteq S\) of finite places, chosen before \(s_0\), with the
following property. For every \(s_0\) with \(\operatorname{Re}s_0=0\) there are a section
\(\varphi\) with `IsSection T T' φ`, a function \(c\), meromorphic on \(\mathbb C\), analytic
at \(s_0\) and with \(c(s_0)\neq0\), and a real \(\sigma\) such that for
\(\operatorname{Re}s>\sigma\):

* the family \(\bigl\|L_v(1+s,\pi_v\times\pi'_v)-1\bigr\|\), over the finite places
  \(v\notin S_0\), is summable, where \(L_v\) is `partialEulerFactor P P' … v`;
* the product of these local factors has a value \(\Lambda\) in the sense of `HasProd`;
* \(c(s)=\Lambda\cdot\texttt{coeff}\ \psi\ \varphi\ s\), the generic Fourier coefficient of
  the cuspidal-pair Eisenstein series of \(\varphi\).

## Proof

The Lean proof is the single term

```
cuspidalPairEisensteinCoefficientReduction
  cuspidalPairEisensteinUnfolding
  cuspidalPairEisensteinLocalNumerator
```

It uses three Library results.

1. `cuspidalPairEisensteinCoefficientReduction`
   ([CuspidalPairEisensteinCoefficientReduction](CuspidalPairEisensteinCoefficientReduction.md))
   proves the implication
   `CuspidalPairEisensteinUnfoldingStatement → CuspidalPairEisensteinLocalNumeratorStatement →
   CuspidalPairEisensteinCoefficientStatement`. It takes \(S_0\) from the local numerator,
   the constant \(\kappa>0\) from the unfolding, and the absolute convergence of the partial
   Euler product from `RankinSelbergGlobal.exists_partialEulerFactor_convergence`; the
   numerator of the conclusion is \(s\mapsto\kappa\,c(s)\).
2. `cuspidalPairEisensteinUnfolding`
   ([CuspidalPairEisensteinUnfoldingProof](CuspidalPairEisensteinUnfoldingProof.md)) proves
   `CuspidalPairEisensteinUnfoldingStatement.{u}`: there is \(\kappa>0\) such that for every
   section \(\varphi\), on a right half-plane,
   \(\texttt{coeff}\ \psi\ \varphi\ s=\kappa\cdot\texttt{openCellIntegral}\ \psi\ \varphi\ s\).
3. `cuspidalPairEisensteinLocalNumerator`
   ([CuspidalPairEisensteinLocalNumeratorProof](CuspidalPairEisensteinLocalNumeratorProof.md))
   proves `CuspidalPairEisensteinLocalNumeratorStatement.{u, uQ}`: one \(S_0\supseteq S\)
   such that at every \(s_0\) on the imaginary axis some section \(\varphi\) and numerator
   \(c\), regular and nonzero at \(s_0\), satisfy
   \(c(s)=L^{S_0}(1+s,\pi\times\pi')\cdot\texttt{openCellIntegral}\ \psi\ \varphi\ s\) on a
   right half-plane.

The universes are passed explicitly: the unfolding statement depends only on `u`, and the
local numerator and the conclusion on `u` and `uQ`.

## Source

The identity is the one in the proof of Shahidi, *On certain L-functions*, Amer. J. Math. 103
(1981), Theorem 5.1, pp. 351–352, specialized to the two-block parabolic of
\(\mathrm{GL}_{r+t+2}\). The proof follows the order of that argument: the coefficient is
unfolded to the open-cell integral by Lemma 2.1 of Shahidi, *Functional equation satisfied by
certain L-functions*, Compositio Math. 37 (1978), pp. 181–182, and the open-cell integral is
factored into local integrals whose unramified values are the reciprocal Euler factors
(Casselman–Shalika, Compositio Math. 41 (1980), Theorem 5.4, p. 227).
