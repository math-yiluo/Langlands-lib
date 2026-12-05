# Unramified factorization of the open-cell integral: proof

Module `Langlands.Global.Factors.CuspidalPairEisensteinUnramifiedFactorizationProof`.

## Statement proved

`Langlands.Global.cuspidalPairEisensteinUnramifiedFactorization :
CuspidalPairEisensteinUnramifiedFactorizationStatement.{u, uQ}` proves the Library statement
`Langlands.Global.CuspidalPairEisensteinUnramifiedFactorizationStatement` of
[CuspidalPairEisensteinUnramifiedFactorizationStatement.md](CuspidalPairEisensteinUnramifiedFactorizationStatement.md),
unchanged and with no further hypotheses, at both of its universe parameters: `u` (the
number field) and `uQ` (the spectral presentations). The theorem has the level parameters
`u` and `uQ`, so it holds at every pair of universe levels.

The statement concerns a number field \(F\) with compact `AdeleQuotient F`, actual cuspidal
realizations `T`, `T'` of \(\mathrm{GL}_{r+1}\) and \(\mathrm{GL}_{t+1}\) with unitary
central characters, spectral presentations `P`, `P'` of them and `Pd` of the contragredient
realization `dualRealization T'`, a unitary character \(\psi\) of \(\mathbb A_F\) trivial on
\(F\), and a finite set \(S\) of finite places containing the three exceptional sets, outside
which every finite component of \(\psi\) has conductor \(\mathcal O_v\). For every section
\(\varphi\) built from cusp forms spherical outside \(S\) there is \(\sigma\) such that, for
\(\operatorname{Re}s>\sigma\), if the open-cell integrand `openCellIntegrand ψ.complex φ s` is
integrable for `openCellHaar F r t`, then

\[
L^{S}(1+s,\pi\times\pi')\cdot I(\varphi,s)=I_{S}(\varphi,s),
\]

where \(L^S\) is `RankinSelbergGlobal.partialEulerProduct P P'`, \(I\) is `openCellIntegral`
and \(I_S\) is `partialOpenCellIntegral`, the integral over the matrices integral at every
finite place outside \(S\).

## Proof

The Lean proof is the single term

```
cuspidalPairEisensteinUnramifiedFactorizationReduction Shahidi.unramifiedOpenCellSum
```

with the universe levels passed through: the reduction at `u, uQ` and the local sum at `u`.
It applies two theorems of the Library.

1. **The reduction.** `Langlands.Global.cuspidalPairEisensteinUnramifiedFactorizationReduction`
   (module `Langlands.Global.Factors.CuspidalPairEisensteinUnramifiedFactorizationReduction`;
   see [its page](CuspidalPairEisensteinUnramifiedFactorizationReduction.md)) proves
   `CuspidalPairEisensteinUnramifiedFactorizationReductionStatement.{u, uQ}`, the implication

   ```text
   Shahidi.UnramifiedOpenCellSumStatement.{u} →
     CuspidalPairEisensteinUnramifiedFactorizationStatement.{u, uQ}
   ```

   Its proof bounds the Satake parameters of `P` and `P'` outside their exceptional sets,
   identifies the spectrum of `Pd` at each place \(v\notin S\) with the inverse of that of
   `P'`, and so writes the inverse local factor \(L_v(1+s)^{-1}\) of \(L^S\) as
   \(\prod_{i,j}(1-a_i c_j^{-1}q_v^{-1-s})\). At one place \(v\notin S\) at a time, the local
   sum statement evaluates the sum of the integrand over the classes
   \(M(F_v)/M(\mathcal O_v)\) as this product, so enlarging the set of places at which the
   matrices may be non-integral multiplies the restricted integral by \(L_v(1+s)^{-1}\). An
   exhaustion of the adelic matrix space then gives
   \(I(\varphi,s)=p\cdot I_S(\varphi,s)\) with \(p=\prod_{v\notin S}L_v(1+s)^{-1}\), and
   \(L^S(1+s)\cdot p=1\) on the half-plane where the Euler product converges absolutely.
2. **The local sum.** `Langlands.Shahidi.unramifiedOpenCellSum` (module
   `Langlands.Representation.Shahidi.UnramifiedOpenCellSumProof`; see
   [its page](../../Representation/Shahidi/UnramifiedOpenCellSumProof.md)) proves
   `Langlands.Shahidi.UnramifiedOpenCellSumStatement.{u}` without hypotheses: for ranks
   \(r\), \(t\) and bounds \(A\), \(B\) there is \(\sigma\) such that for every \(p\)-adic
   field \(K\), additive character of conductor \(\mathcal O\), uniformizer, tuples \(a\),
   \(c\) with \(|a_i|\le q^{A}\) and \(|c_j^{-1}|\le q^{B}\), \(\operatorname{Re}s>\sigma\)
   and function \(f\) with the two-block transformation law,
   \[
   \sum_{Y\in M(K)/M(\mathcal O)} f(w\,u'(Y))\,\overline{\psi(Y_{t,0})}
   =\prod_{i,j}\bigl(1-a_i c_j^{-1}q^{-1-s}\bigr),
   \]
   the sum being unconditionally convergent.

Applying the implication of step 1 to the theorem of step 2 gives the statement.

## Provenance

The statement is the unramified half of the proof of Theorem 5.1 in F. Shahidi, *On certain
L-functions*, Amer. J. Math. 103 (1981) (`shahidi-1981-certain-l`), pp. 351–352 (PDF
pp. 56–57): for a factorizable section the Fourier coefficient is a product of local values,
and at each unramified place the local value is \(L(1+s,\pi_v\times\pi'_v)^{-1}\) by
W. Casselman and J. Shalika, *The unramified principal series of p-adic groups II. The
Whittaker function*, Compositio Math. 41 (1980) (`casselman-shalika-1980-whittaker`),
Theorem 5.4, p. 227 (PDF p. 22). In the Lean route the local value is the statement
`Shahidi.UnramifiedOpenCellSumStatement`, and the product over the places is taken by the
exhaustion in the reduction; the division of the proof into these two results is internal to
the Library. The pages of the two modules named above describe their proofs.
