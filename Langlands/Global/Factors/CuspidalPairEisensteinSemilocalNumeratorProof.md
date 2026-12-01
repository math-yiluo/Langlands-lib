# The semilocal numerator of the cuspidal-pair Eisenstein open-cell integral: proof

Module `Langlands.Global.Factors.CuspidalPairEisensteinSemilocalNumeratorProof`.

## Statement proved

`Langlands.Global.cuspidalPairEisensteinSemilocalNumerator :
CuspidalPairEisensteinSemilocalNumeratorStatement.{u}` proves the Library statement
`Langlands.Global.CuspidalPairEisensteinSemilocalNumeratorStatement` of
[CuspidalPairEisensteinSemilocalNumeratorStatement](CuspidalPairEisensteinSemilocalNumeratorStatement.md).
The statement and its universe `u` are unchanged.

Take a number field \(F\) with compact `AdeleQuotient F`, two actual cuspidal realizations
`T`, `T'` of \(\mathrm{GL}_{r+1}\) and \(\mathrm{GL}_{t+1}\) with unitary central characters, a
standard additive character \(\psi\) and a finite set \(S\) of finite places. The theorem gives a
finite set \(S_0 \supseteq S\) of finite places, chosen before \(s_0\), such that for every
\(s_0\) with \(\operatorname{Re}s_0=0\) there are

- a section \(\varphi\) with `IsSection T T' φ` and `IsSphericalSectionOutside T T' S₀ φ`;
- a function \(c\), meromorphic on \(\mathbb C\), analytic at \(s_0\) and with \(c(s_0)\neq0\);
- a real \(\sigma\) with \(c(s)=\) `partialOpenCellIntegral ψ S₀ φ s` whenever
  \(\operatorname{Re}s>\sigma\).

Here `partialOpenCellIntegral ψ S₀ φ s` is the open-cell integral over the adelic matrices
integral outside \(S_0\).

## Proof

The Lean proof is the single term

```
cuspidalPairEisensteinSemilocalNumeratorReduction cuspidalPairEisensteinArchimedeanNumerator
```

and combines two results of the Library.

1. **The archimedean numerator.** The module
   `Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanNumeratorProof` proves
   `Langlands.Global.cuspidalPairEisensteinArchimedeanNumerator :
   CuspidalPairEisensteinArchimedeanNumeratorStatement.{u}`; see
   [its page](CuspidalPairEisensteinArchimedeanNumeratorProof.md). It gives one finite set
   \(S_1\) of finite places such that for every \(s_0\) with \(\operatorname{Re}s_0=0\) some
   section \(\varphi_0\), spherical outside \(S_1\), has an archimedean open-cell integral
   (the integrand evaluated at the adelic matrices with archimedean component \(X\) and finite
   components \(0\), integrated against `archimedeanOpenCellHaar F r t`) that converges
   absolutely on a right half-plane and agrees there with a meromorphic function analytic and
   nonzero at \(s_0\).
2. **The reduction.** The module
   `Langlands.Global.Factors.CuspidalPairEisensteinSemilocalNumeratorReduction` proves
   `Langlands.Global.cuspidalPairEisensteinSemilocalNumeratorReduction`, the implication
   `CuspidalPairEisensteinArchimedeanNumeratorStatement.{u} →
   CuspidalPairEisensteinSemilocalNumeratorStatement.{u}`; see
   [its page](CuspidalPairEisensteinSemilocalNumeratorReduction.md). In outline:
   - It puts \(S_0=S\cup S_1\cup T_\psi\), where \(T_\psi\) is a finite set of finite places
     outside which the components of \(\psi\) are trivial on the integers
     (`FiniteTranslation.exists_finiteBox_eq_one`). This choice does not depend on \(s_0\).
   - At a given \(s_0\) it multiplies the section \(\varphi_0\) of the premise by the indicator
     `SemilocalCutoff.cutoff r t S₀ ε` of the matrices whose open-cell coordinate is small at
     every place of \(S_0\). The product is a section spherical outside \(S_0\)
     (`SemilocalCutoff.isSection_cutoff_mul`,
     `SemilocalCutoff.isSphericalSectionOutside_cutoff_mul`).
   - On the support of the cutoff, translating by a matrix with archimedean component \(0\)
     and small integral finite components changes neither the section (by its right
     invariance and its sphericity outside \(S_1\)) nor the additive phase. So the partial
     open-cell integrand of the cut-off section equals the archimedean integrand of
     \(\varphi_0\) at the archimedean component (`FiniteTranslation.openCellIntegrand_add_of_invariant`,
     `FiniteTranslation.twisted_mul_openCellUnipotent`). These namespaces lie in
     `Langlands.Global.CuspidalPairEisenstein`.
   - The measure comparison `ArchimedeanMeasure.exists_setIntegral_comp_archimedeanPart`
     gives \(\kappa\neq0\) with \(\int_R G(Y_\infty)\,dY=\kappa\int G(X)\,dX\), where \(R\) is
     the open set of matrices integral outside \(S_0\) and small at the places of \(S_0\), over
     which the partial integral of the cut-off section runs. The returned function is
     \(c=\kappa c_0\), where \(c_0\) is the function of the premise, with the same \(\sigma\).

The reduction uses the hypotheses \(\operatorname{Re}s_0=0\) and unitarity of the central
characters only by passing them to the archimedean numerator.

## Provenance

The statement is the part of the proof of Theorem 5.1 in F. Shahidi, *On certain
L-functions*, Amer. J. Math. 103 (1981) (`shahidi-1981-certain-l`), pp. 351–352 (PDF pp.
56–57), at the finitely many places of \(S\) and the archimedean places. Shahidi writes the
semilocal factor of a factorizable section as the product \(\prod_{v\in S}W_v(e_v)\) of local
values, continues the archimedean factors by Proposition 3.2, p. 333 (PDF p. 38), and the
finite ones by Proposition 3.1, p. 332 (PDF p. 37), and chooses local data with
\(W_v(e_v)\neq0\) on p. 352.

The Lean proof follows a different route at the finite places. It does not factor the
global Whittaker coefficient and does not use Proposition 3.1: the cutoff at the places of
\(S_0\) turns their contribution into the nonzero constant \(\kappa\), as explained on the
page of `CuspidalPairEisensteinSemilocalNumeratorReduction`. The archimedean analytic content,
which goes back to Shahidi's Proposition 3.2, enters through
`cuspidalPairEisensteinArchimedeanNumerator`; its page gives the sources and the
finite-place lift used there.
