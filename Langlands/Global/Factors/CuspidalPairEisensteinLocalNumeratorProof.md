# The local numerator of the cuspidal-pair Eisenstein open-cell integral: proof

Module `Langlands.Global.Factors.CuspidalPairEisensteinLocalNumeratorProof`.

## Statement proved

`Langlands.Global.cuspidalPairEisensteinLocalNumerator :
CuspidalPairEisensteinLocalNumeratorStatement.{u, uQ}` proves the Library statement
`Langlands.Global.CuspidalPairEisensteinLocalNumeratorStatement` of
[CuspidalPairEisensteinLocalNumeratorStatement](CuspidalPairEisensteinLocalNumeratorStatement.md).
The statement and its universes `u` (the number field) and `uQ` (the spectral presentations)
are unchanged.

Take a number field \(F\) with compact `AdeleQuotient F` and two actual cuspidal realizations
`T`, `T'` of \(\mathrm{GL}_{r+1}\) and \(\mathrm{GL}_{t+1}\) with unitary central characters.
Take spectral presentations `P` of `T` and `P'` of `T'`, a finite set \(S\) of finite places
containing both exceptional sets, and a standard additive character \(\psi\). The theorem
gives **one** finite set \(S_0\supseteq S\) of finite places, chosen before \(s_0\), with the
following property. For every \(s_0\) with \(\operatorname{Re}s_0=0\) there are a section
\(\varphi\) with `IsSection T T' φ`, a function \(c\), meromorphic on \(\mathbb C\), analytic
at \(s_0\) and with \(c(s_0)\neq0\), and a real \(\sigma\) such that

\[
c(s)=L^{S_0}(1+s,\pi\times\pi')\cdot\texttt{openCellIntegral}\ \psi\ \varphi\ s
\qquad(\operatorname{Re}s>\sigma).
\]

Here \(L^{S_0}\) is `partialEulerProduct P P'`, the Euler product of the two original
presentations over the finite places outside \(S_0\).

## Proof

The Lean proof is the single term

```
cuspidalPairEisensteinLocalNumeratorReduction
  cuspidalPairEisensteinOpenCellConvergence
  (cuspidalPairEisensteinUnramifiedFactorizationReduction Shahidi.unramifiedOpenCellSum)
  (cuspidalPairEisensteinSemilocalNumeratorReduction cuspidalPairEisensteinArchimedeanNumerator)
```

It supplies the three premises of the implication
`Langlands.Global.cuspidalPairEisensteinLocalNumeratorReduction` (module
`Langlands.Global.Factors.CuspidalPairEisensteinLocalNumeratorReduction`; see
[its page](CuspidalPairEisensteinLocalNumeratorReduction.md)). Each premise is a theorem of the
Library or an implication of the Library applied to one.

1. **Convergence.** `Langlands.Global.cuspidalPairEisensteinOpenCellConvergence` (module
   `Langlands.Global.Factors.CuspidalPairEisensteinOpenCellConvergenceProof`) proves
   `CuspidalPairEisensteinOpenCellConvergenceStatement.{u}`: for a section \(\varphi\) with
   `IsSection T T' φ` there is \(\sigma\) such that `openCellIntegrand ψ φ s` is integrable
   for `openCellHaar` whenever \(\operatorname{Re}s>\sigma\).
2. **The unramified factorization.**
   `Langlands.Global.cuspidalPairEisensteinUnramifiedFactorizationReduction` (module
   `Langlands.Global.Factors.CuspidalPairEisensteinUnramifiedFactorizationReduction`) derives
   `CuspidalPairEisensteinUnramifiedFactorizationStatement.{u, uQ}` from the local sum
   `Langlands.Shahidi.UnramifiedOpenCellSumStatement`. That statement is proved by
   `Langlands.Shahidi.unramifiedOpenCellSum` (module
   `Langlands.Representation.Shahidi.UnramifiedOpenCellSumProof`). The factorization concerns
   a finite set \(S\) containing the exceptional sets of `P`, `P'` and of a presentation of
   `dualRealization T'`, outside which \(\psi\) has unramified local components, and a section
   \(\varphi\) spherical outside \(S\). On a right half-plane where the open-cell integrand is
   integrable it gives
   \(L^{S}(1+s,\pi\times\pi')\cdot I(\varphi,s)=I_{S}(\varphi,s)\). Here \(I\) is
   `openCellIntegral` and \(I_S\) is `partialOpenCellIntegral`, the integral over the
   matrices integral at every finite place outside \(S\). The reduction applies the local sum
   one finite place at a time and passes to the limit by an exhaustion of the adelic matrix
   space.
3. **The semilocal numerator.**
   `Langlands.Global.cuspidalPairEisensteinSemilocalNumeratorReduction` (module
   `Langlands.Global.Factors.CuspidalPairEisensteinSemilocalNumeratorReduction`; see
   [its page](CuspidalPairEisensteinSemilocalNumeratorReduction.md)) derives
   `CuspidalPairEisensteinSemilocalNumeratorStatement.{u}` from
   `CuspidalPairEisensteinArchimedeanNumeratorStatement.{u}`. That statement is proved by
   `Langlands.Global.cuspidalPairEisensteinArchimedeanNumerator` (module
   `Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanNumeratorProof`; see
   [its page](CuspidalPairEisensteinArchimedeanNumeratorProof.md)). The archimedean numerator
   fixes a finite set \(S_1\) before \(s_0\). For each \(s_0\) it supplies a section spherical
   outside \(S_1\) whose archimedean open-cell integral equals, on a right half-plane, a
   meromorphic function analytic and nonzero at \(s_0\). The theorem
   `exists_finiteBox_eq_one` (module
   `Langlands.Global.Factors.CuspidalPairEisensteinOpenCellFiniteTranslation`) supplies a
   finite set \(T_\psi\) of finite places and nonzero \(a_v\) with \(|a_v|_v\le1\). Then
   \(\psi(x)=1\) for every adele \(x\) with archimedean component \(0\), integral components at
   every finite place and \(|x_v|_v<|a_v|_v\) at the places \(v\in T_\psi\). The semilocal
   reduction enlarges the given set by \(S_1\) and by \(T_\psi\). It multiplies the section by a
   cutoff supported on matrices with small entries at the places of the enlarged set. A
   finite-translation invariance argument and a Haar measure comparison then identify the
   partial open-cell integral with a fixed nonzero scalar times the archimedean integral.

Inside `cuspidalPairEisensteinLocalNumeratorReduction`, the original set is enlarged by the
finite additive support of \(\psi\) and the exceptional set of the contragredient
presentation. That presentation comes from `Automorphic.cuspidalDualPresentationExistence`.
The semilocal numerator is applied to this union. This gives one set \(S_0\) before \(s_0\) is
chosen. For each \(s_0\) with \(\operatorname{Re}s_0=0\), the semilocal numerator supplies an
actual section \(\varphi\) and a meromorphic function \(c\) that is analytic and nonzero at
\(s_0\). On a right half-plane \(c\) equals the open-cell integral restricted to matrices
integral outside \(S_0\). The convergence theorem makes the integrand integrable after the
half-plane bound is increased. The unramified factorization then identifies the restricted
integral with \(L^{S_0}(1+s,\pi\times\pi')\cdot\) `openCellIntegral ψ φ s` for the original
two presentations.

## Provenance

The decomposition follows the proof of Theorem 5.1 in F. Shahidi, *On certain
L-functions*, Amer. J. Math. 103 (1981) (`shahidi-1981-certain-l`), pp. 351–352 (PDF pp. 56–57).
There Shahidi fixes a finite set \(S\) of places containing the archimedean ones and all
ramification. For \(\operatorname{Re}s\) large and a factorizable section whose spherical
inducing vectors at the finite places outside \(S\) are normalized by \({}^0W_v(e_v)=1\), the
Fourier coefficient of the Eisenstein series at the identity is the product of the local
Whittaker values \(W_v(e_v)\) at the places of \(S\) and the reciprocal partial L-factors
(p. 352). In the two-block case the latter factor is \(L^{S}(1+s,\pi\times\pi')^{-1}\).
Correspondingly, the unramified factorization above has
\(I_{S_0}(\varphi,s)=L^{S_0}(1+s,\pi\times\pi')\cdot I(\varphi,s)\). Its proof multiplies by
the inverse local factors one place at a time as the domain is exhausted and cancels their
product against `partialEulerProduct`. Propositions 3.1 and 3.2, pp. 332–333 (PDF pp. 37–38),
and the example after Theorem 4.1, p. 344 (PDF p. 49), give the continuation and the nonzero
choice of the local Jacquet integrals in the semilocal factor. The unramified product uses
W. Casselman and J. Shalika, *The unramified principal series of p-adic groups II*, Compositio
Math. 41 (1980) (`casselman-shalika-1980-whittaker`), Theorem 5.4, p. 227 (PDF p. 22), with the
crossing-root normalization of Shahidi (1981), §2.3, pp. 324–325 (PDF pp. 29–30). The
exchanged-radical coordinates are those of F. Shahidi, *Fourier transforms of intertwining
operators and Plancherel measures for GL(n)*, Amer. J. Math. 106 (1984)
(`shahidi-1984-fourier`), (0.2), p. 72.

The Lean route differs from Shahidi's argument in the semilocal factor. It does not factor the
global Whittaker coefficient over the places of \(S_0\). The finite places of \(S_0\)
contribute a single nonzero Haar scalar through the cutoff, and the archimedean Jacquet
integral supplies the continuation and the nonvanishing at \(s_0\). The pages of the three
modules named above give the details.
