# Jacquet–Shalika cuspidal spectral rigidity

`Langlands.Automorphic.Unramified.cuspidalSpectralRigidity` proves
`Langlands.Automorphic.Unramified.CuspidalSpectralRigidityStatement.{uF, uV}`,
with all hypotheses of the statement, the universe `uF` of the number field and
the universe `uV` of the presentation carriers. Over every number field
\(F\) with compact adele quotient it gives the three conjuncts:

1. `CuspidalPowerTraceIndependenceStatement`: the positive power traces of
   the supplied spectral systems of an injective family of full cuspidal
   classes are linearly independent outside any finite set of finite places
   containing the exceptional sets.
2. `CuspidalPowerTraceConstituentRecoveryStatement`: two finite lists of full
   cuspidal classes, with repetitions, whose summed spectral systems have the
   same positive power traces outside a finite set agree up to a bijection of
   their index types.
3. `CuspidalEulerConstituentRecoveryStatement`: the same recovery from
   equality of the products of the local Euler denominator polynomials.

[Target statement](CuspidalSpectralRigidityStatement.md)

## Proof

The Lean proof is one application. The first component of
`cuspidalSpectralRigidityLandauReduction` derives
`CuspidalSpectralRigidityStatement` from `CuspidalPairPoleStatement`
once `CuspidalPairAbsoluteConvergenceStatement` is given. The proof supplies
the two premises at the universes `uF` and `uV`:

- `Langlands.Global.cuspidalPairAbsoluteConvergence` treats pairs of cuspidal
  realizations with unitary central characters and spectral presentations of
  them. Outside any finite set of finite places containing both exceptional sets,
  and for `Re s > 1`, it proves absolute convergence of the double logarithmic
  series and of the partial Euler product, and that the product is the
  exponential of the series (Jacquet–Shalika I, Theorem (5.3), which assumes
  both representations unitary). Without unitarity the convergence fails: over
  \(\mathbb{Q}\), the pair \(|\cdot|^{-2}\), \(1\) of characters has local
  parameters \(q_v^2\) and \(1\), and at \(s = 2\) its logarithmic terms are
  \(1/k\). The reduction applies the theorem only to the normalized
  realizations described below and their conjugates.
  [Absolute convergence](../../Global/Factors/CuspidalPairAbsoluteConvergence.md)
- `Langlands.Global.CuspidalPairPoles.cuspidalPairPole` proves the pole
  profile of the completed L-functions of pairs of cuspidal realizations trivial
  on the split centre: at most simple poles at \(0\) and \(1\), which occur
  exactly for an equal-rank contragredient pair (Getz–Hahn, Theorem 11.7.1).
  [Completed pair poles](../../Global/Factors/CuspidalPairPoleProof.md)

Inside the reduction the argument runs as follows.
`partialPairContinuationReduction` removes the archimedean factors and the
finitely many omitted finite factors from the completed L-function. For a
pair of realizations with unitary central characters, trivial on the split
centre, and presentations of them whose components at all finite places are
irreducible and admissible, this gives a meromorphic continuation of the
partial pair L-function
from `Re s > 1`, analytic away from \(0\) and \(1\), whose meromorphic order at
\(1\) is at least \(-1\), and nonnegative unless the pair is contragredient.
`landauAsymptoticsReduction` determines the exact orders at the boundary
points \(1 + i\theta\) by Landau's positivity argument. In the contragredient
case at \(\theta = 0\) the logarithmic series is a series of squared power
traces, which forces a pole. In the other cases the product of four partial
L-functions is the exponential of a nonnegative series, which forces order
zero. It converts these orders into the limits of the pair logarithmic series
divided by \(\log(1/(\sigma-1))\) as \(\sigma \to 1^+\); this is
Jacquet–Shalika II, Theorem (4.1).
[Partial continuation](../../Global/Factors/CuspidalPairPartialContinuation.md)
[Landau orders](../../Global/Factors/CuspidalPairLandauOrders.md)

`cuspidalPowerTraceIndependence_of_pairLogAsymptotics` proves the first
conjunct from these limits, as in Jacquet–Shalika II, Theorem (4.2). It writes
the \(i\)th realization as the twist by \(|\det|^{\ell_i}\), with
\(\ell_i \in \mathbb{C}\), of a realization \(U_i\) trivial on the split
centre (`exists_normPower_twist`). Then \(U_i\) and its conjugate have unitary
central characters, so the convergence and limits above apply to the pairs
formed from them. The original power traces are then the traces of \(U_i\) times
\(q_v^{-k\ell_i}\). Suppose some coefficient is nonzero. The proof selects an
index \(i_0\) of least \(\operatorname{Re} \ell_i\) among the nonzero
coefficients. The test spectrum is that of the conjugate of \(U_{i_0}\), which
realizes the contragredient \(U_{i_0}^\vee\). At each place \(v\) outside the
enlarged finite set and each \(k > 0\), the proof multiplies the relation by
the \(k\)th power trace of \(U_{i_0}^\vee\) at \(v\) times
\(q_v^{-k(\sigma - \ell_{i_0})}/k\), for real \(\sigma > 1\), and sums over
\(v\) and \(k\). The result is a zero linear combination, with the original
coefficients, of the logarithmic series of the pairs
\(U_{i_0}^\vee \times U_i\) at \(\sigma + \ell_i - \ell_{i_0}\). After division
by \(\log(1/(\sigma-1))\) and \(\sigma \to 1^+\), the terms with larger
\(\operatorname{Re} \ell_i\) tend to \(0\) by absolute convergence. By the
limits above, a term with equal real part has a nonzero limit only when
\(\ell_i = \ell_{i_0}\), the ranks agree and the conjugate of \(U_{i_0}\)
realizes the contragredient of \(U_i\). Then the original full classes agree,
so \(i = i_0\) by injectivity. The pair \(U_{i_0}^\vee \times U_{i_0}\)
has limit \(1\). The limit of the combination is therefore the coefficient at
\(i_0\), which must vanish, a contradiction. Jacquet–Shalika pair the
conjugate trace in the same way (II, §4.1, display (2), and §4.2,
displays (4)–(7)).
[Independence reduction](CuspidalPowerTraceIndependenceReduction.md)

`cuspidalSpectralRigidity_of_independence` derives the two recovery conjuncts.
Two spectral systems attached to one full cuspidal class have the same power
traces outside both exceptional sets. Grouping the two lists by class turns
equal power-trace sums into a vanishing relation whose coefficients are
differences of multiplicities. Independence makes these coefficients zero,
which gives the bijection. Equal Euler polynomials have equal reciprocal root
multisets and hence equal power traces, which reduces the third conjunct to the
second. This is the numerical step of the proof of Jacquet–Shalika II,
Theorem (4.4).
[Recovery reduction](CuspidalSpectralRigidityReduction.md)
[Landau reduction](CuspidalSpectralRigidityLandauReduction.md)

The route differs from Jacquet–Shalika II in two places. First, the bound on
the order at \(s = 1\) comes from the completed L-function of Getz–Hahn,
Theorem 11.7.1, while Jacquet–Shalika II, Proposition (3.6), reads the residue
off the global Rankin–Selberg integral. Second, Jacquet–Shalika II cite
Shahidi's nonvanishing on `Re s = 1` (their (3.7)). Here the exact orders,
including the simple pole, come from the positivity arguments above, the
four-factor one as recorded by Sarnak. The proof therefore uses neither local
regularity of the omitted factors at \(s = 1\) nor a separate nonvanishing
theorem.

## Sources

- H. Jacquet and J. Shalika, *On Euler Products and the Classification of
  Automorphic Forms II*, Amer. J. Math. **103** (1981), 777–815. Proposition
  (3.6), printed p. 802 (PDF p. 27); (3.7), printed p. 804 (PDF p. 29);
  Theorem (4.1) and its proof, printed pp. 805–806 (PDF pp. 30–31); Theorem
  (4.2) and its proof, printed pp. 806–807 (PDF pp. 31–32); Theorem (4.4) and
  its proof, printed p. 809 (PDF p. 34). Registered source
  `jacquet-shalika-1981-euler-ii`, SHA-256
  `4d3f68841a558631a1624482d497665c2b52059bb9e0b7333948b8d1610b57d8`.
- H. Jacquet and J. Shalika, *On Euler Products and the Classification of
  Automorphic Representations I*, Amer. J. Math. **103** (1981), 499–558.
  Lemma (5.2), printed pp. 554–555 (PDF pp. 56–57); Theorem (5.3), printed
  p. 555 (PDF p. 57), proof pp. 555–557 (PDF pp. 57–59). Registered source
  `provided-6d5abbbab517cf7269b6ab243e0d7a101940980b658f88cb722e13748f802ad4`,
  SHA-256 `c6b669ccf00a3ce35c10aa60f3dc7538d6269bf279791e5286b893c597275620`.
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*
  (2024), Theorem 11.7.1, printed p. 309 (PDF p. 320). Registered source
  `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
- P. Sarnak, *Nonvanishing of L-functions on Re(s) = 1*, IAS author
  manuscript (2004), §1, display (5), PDF p. 3, for the four-factor
  positivity argument. Registered source `sarnak-nonvanishing-line-one`,
  SHA-256 `f1e1acb1af252fdf5c4dbad1e6bd2eeb7cbefb6eeff10f66dd5cb9ed4402d77d`.
