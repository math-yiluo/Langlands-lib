# Kernels of standard intertwiners at exceptional characters

This module compares the kernels of the standard intertwining operators on
the genuine principal series \(V(P)\) of a Kazhdan–Patterson cover of
\(\mathrm{GL}_{s+1}(F)\) at an exceptional character \(P\). The results are
the kernel inclusions used in the proof of Kazhdan–Patterson, Theorem I.2.9.
Let \(I_0\) be the absolutely convergent standard integral along a lift of
the longest permutation \(w_0\) (`Fin.revPerm`), and \(I\) the one along a
lift of a permutation \(w\), both for Haar measures. Then
\[
  \ker I\subseteq\ker I_0\quad\text{always},\qquad
  \ker I_0\not\subseteq\ker I\quad\text{if } w\ne w_0 .
\]

Notation is that of `KPPrincipalSeriesIntegral` and
`KPNormalizedWeylIntertwiningStatement`. `HasKPIntertwiningIntegral` is the
standard integral over \(U_g\) for a lift \(g\) of a permutation matrix.
`IsKPRegularizedIntertwinerAt` says that an operator is the value at the
trivial unramified parameter of a Laurent family which, on the convergence
chamber, is `kpIntertwiningRegularizingFactor` times the standard integral.
`IsKPExceptionalCharacter` is the exceptional condition on the central
character; for such \(P\) the root power characters are the powers
\(|\cdot|^{j-i}\) of the normalized absolute value
(`kpRootPowerCharacter_exceptional`).

## Hypotheses

The vanishing lemma and the first kernel statement take two Library
statements as hypotheses:

- `KPIntertwiningRationalityAtCover` (from
  `KPIntertwiningRationalityStatement`): the standard integrals extend from
  the convergence chamber to Laurent families with cleared poles. It
  provides the pole-cleared simple operators.
- `KPNormalizedWeylIntertwiningAtCover` (from
  `KPNormalizedWeylIntertwiningStatement`): the composition law for the
  pole-cleared operators, Kazhdan–Patterson Theorem I.2.6, with the
  normalizing denominators \(d_w\) and the conductor and Haar scales.

The second kernel statement uses only the convergence and composition of
absolutely convergent integrals (`kpIntertwiningConvergenceAtCover`,
`kpIntertwiningComposition`).

## Combinatorics of permutations

- `permutationInversionCount_revPerm_mul_add`: \(\ell(w_0u)+\ell(u)=\ell(w_0)\).
  Every inversion of \(u\) is transported by \(w_0\), so the count of
  `GeneralLinear.card_reversedPairs_mul_add` loses exactly the inversions
  of \(u\).
- `exists_castSucc_lt_succ_of_ne_revPerm`: a permutation \(w\ne w_0\) has an
  ascent \(w(i)<w(i+1)\) at some adjacent pair. This is a descent of
  \(w_0w\ne1\) (`SegmentFullJacquet.exists_descent_of_ne_one`).

## Measures and scaling

- `HasKPIntertwiningIntegral.smul_measure`: replacing the measure \(\mu\) by
  \(a\mu\) with \(a<\infty\) replaces the operator by \(a\cdot I\).
- `HasKPIntertwiningIntegral.ker_eq`: two absolutely convergent standard
  integrals along equal lifts, for any two Haar measures, have the same
  kernel. Both measures are finite nonzero multiples of the inversion
  measure (`exists_eq_smul_kpInversionMeasure`), and a vector lies in the
  kernel exactly when every scalar integral for the inversion measure
  vanishes.
- `KPPrincipalSeriesIntertwiner.ker_eqRec`: transporting the target along
  an equality of inducing data does not change the kernel.
- `measure_ringOfIntegers_toReal_ne_zero`: \(\mu_F(\mathcal O_F)\) is a
  nonzero real number for a Haar measure \(\mu_F\) on \(F\), since
  \(\mathcal O_F\) is open and compact.

## Pole-cleared operators

- `IsKPRegularizedIntertwinerAt.smul_measure`: scaling the measure by a
  finite constant scales the pole-cleared operator and its family.
- `IsKPRegularizedIntertwinerAt.exists_eq_smul_of_norm_lt_one`: if the
  root power characters of the original data have absolute value less than
  one at the uniformizing element on all inversions of \(w\), the
  pole-cleared operator is `kpIntertwiningRegularizingFactor` times an
  absolutely convergent standard integral for the same measure. This is the
  chamber property of the family at the parameter \(z=1\).
- `kpIntertwiningNormalizationScale_ne_zero`: the conductor and Haar scale
  of Theorem I.2.6 is nonzero when the Haar constant is nonzero.
- `kpRootPowerCharacter_of_weylTwist_simple_exceptional`: if \(R^s\) is
  exceptional for a simple reflection \(s\), then the root power character
  of \(R\) at \((a,b)\) is \(|\cdot|^{s(b)-s(a)}\)
  (`kpRootPowerCharacter_weylTwist` and `kpRootPowerCharacter_exceptional`).

## The vanishing lemma

`HasKPIntertwiningIntegral.comp_regularized_simple_eq_zero`: let
\(P=R^s\) be exceptional with \(s\) simple, let \(J_s:V(R)\to V(P)\) be a
pole-cleared simple operator and \(I_0\) an absolutely convergent longest
integral at \(P\), for any lifts and Haar measures. Then
\(I_0\circ J_s=0\).

Proof. Normalize the measure on the simple lift (`smul_measure`, and
`exists_kpIntertwiningNormalizedHaarMeasure`); this changes \(J_s\) by a
nonzero scalar. Apply Theorem I.2.6 at \(R\) with \(w_1=w_2=s\):
\[
  d_s(\chi_P)\,d_s(\chi_R)\,a_{ss}\cdot J_{ss}
    = d_{ss}(\chi_R)\,a'_s\,a_s\cdot (J'_s\circ J_s),
\]
where \(J'_s\) is the pole-cleared simple operator at \(P\), \(J_{ss}\) the
pole-cleared operator of \(ss=1\) at \(R\), and the \(a\) are the conductor
and Haar scales. The root power characters of \(R\) are
\(|\cdot|^{s(b)-s(a)}\). So \(d_s(\chi_R)=0\), because the root character at
the simple pair is \(|\cdot|^{-1}\)
(`kpIntertwiningNormalizingDenominator_eq_zero_of_rootPowerCharacter_eq_zpow`),
while \(ss=1\) has no inversions, so \(d_{ss}(\chi_R)\ne0\)
(`kpIntertwiningNormalizingDenominator_ne_zero_of_rootPowerCharacter_eq_zpow`),
and the scales are nonzero. Hence \(J'_s\circ J_s=0\). At the exceptional \(P\) the simple inversion
lies in the convergence chamber, so \(J'_s=E_s(\chi_P)\,I_s\) with \(I_s\)
the convergent simple integral and \(E_s(\chi_P)\ne0\)
(`kpIntertwiningRegularizingFactor_ne_zero_of_isKPExceptionalCharacter`).
So \(I_s\circ J_s=0\). Finally, \(w_0=(w_0s)\,s\) is length additive and
\(P^s\) lies in the convergence chamber of \(w_0s\), so the convergent
integral along the lift \(g_0g_s^{-1}\cdot g_s\) is the composite of
\(I_s\) and a convergent integral along \(g_0g_s^{-1}\)
(`kpIntertwiningComposition`). That composite has the kernel of \(I_0\)
(`ker_eq`), and it kills the image of \(J_s\).

## Kernel comparisons

- `HasKPIntertwiningIntegral.not_ker_le_of_ne_revPerm`: for \(w\ne w_0\),
  \(\ker I_0\not\subseteq\ker I\).

  Proof. Choose an adjacent ascent \(w(i)<w(i+1)\) and let \(s\) be the
  simple reflection at \(i\), so \(\ell(ws)=\ell(w)+1\). Let \(g_s\) lift
  \(s\). Then \(P=(P^{g_s})^{g_s^{-1}}\)
  (`KPPrincipalSeriesCharacter.weylTwist_simple_inverse`), and
  `KPIntertwiningRationalityAtCover` gives a pole-cleared simple operator
  \(J_s:V(P^{g_s})\to V(P)\). By the vanishing lemma its image lies in
  \(\ker I_0\). Its regularizing factor at \(P^{g_s}\) is nonzero
  (`kpIntertwiningRegularizingFactor_kpWeylTwist_ne_zero_of_isKPExceptionalCharacter`),
  so \(I\circ J_s\ne0\) by
  `HasKPIntertwiningIntegral.comp_regularized_ne_zero`. Hence the image of
  \(J_s\) is not inside \(\ker I\).
- `norm_kpRootPowerCharacter_weylTwist_lt_one`: at a Weyl pullback \(P^v\)
  of an exceptional character, the root character at \((a,b)\) has absolute
  value less than one at an element of order one when
  \(v^{-1}(a)<v^{-1}(b)\).
- `HasKPIntertwiningIntegral.ker_le_ker_revPerm`: for every \(w\),
  \(\ker I\subseteq\ker I_0\).

  Proof. Exceptional characters lie in the convergence chamber of every
  permutation, and \(P^w\) lies in the convergence chamber of \(w_0w^{-1}\)
  (`norm_kpRootPowerCharacter_weylTwist_lt_one`). Since
  \(\ell(w_0w^{-1})+\ell(w)=\ell(w_0)\), the convergent integral along
  \((g_0g^{-1})\,g\) is the composite of a convergent integral along \(g\)
  and one along \(g_0g^{-1}\) (`kpIntertwiningComposition`). By `ker_eq`
  it has the kernel of \(I_0\), and the integral along \(g\) has the kernel
  of \(I\).

## Source

Kazhdan–Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §I.2,
proof of Theorem I.2.9, pp. 72–73 (PDF pp. 39–40), using Theorem I.2.6 and
Proposition I.2.3. The proof there shows that \(I_{w_0}\) vanishes on the
image of \(I_s\) for simple \(s\) and that \(I_w\circ I_s\ne0\) when
\(\ell(ws)>\ell(w)\). This module proves those two facts for convergent
operators at the exceptional point itself, via the denominator \(d_s\) of
Theorem I.2.6, without composing families at the degenerate point, and
records them as the two kernel comparisons above.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
