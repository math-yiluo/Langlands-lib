# Recovery of a cuspidal inducing class and its norm exponent: proof

`Langlands.Global.cuspidalInducingExponentRecovery` proves
`Langlands.Global.CuspidalInducingExponentRecoveryStatement.{u}` unchanged. The
universe parameter `u` is that of the number field.

[Target statement](CuspidalInducingExponentRecoveryStatement.md)

Let `F` be a number field with the Library's compactness hypothesis on
`AdeleQuotient F`. Let `T` and `T'` be cuspidal realizations of `GL_(r+1)` and
`GL_(s+1)` over `F`, each trivial on the positive split centre
(`CuspidalPairPoles.IsTrivialOnSplitCentre`), and let \(z, z'\in\mathbb C\).
Suppose that the determinant twists
`T.heckeDeterminantTwist (HeckeCharacter.normPower F z)` and
`T'.heckeDeterminantTwist (HeckeCharacter.normPower F z')`, that is
\(T|\det|^z\) and \(T'|\det|^{z'}\), have the same positive-rank cuspidal class.
The ranks are not assumed equal. Then \(z=z'\), and `T` and `T'` have the same
positive-rank cuspidal class.

## Proof

1. **Ranks and an equivalence.** The rank of
   `PositiveRankCuspidalClass.ofFixedRank` at index `r` is `r + 1`, so the
   hypothesis gives `r = s`. Then `PositiveRankCuspidalClass.ofFixedRank_injective`
   identifies the isomorphism classes of the two twists at this rank, and
   `isoClass_eq_iff` gives an equivalence `e` of their full operator
   realizations. These are the finite, compact and differential operator actions.

2. **Central characters.** Both realizations are irreducible, so
   `existsUnique_hasCentralCharacter` gives central characters \(\chi\) of `T`
   and \(\chi'\) of `T'`. The twist of `T` by \(\omega=\|\cdot\|^z\) through the
   determinant has central character \(\omega^{r+1}\chi\). This follows from
   `heckeDeterminantTwist_hasCentralCharacter` on the finite realization, which
   `OperatorRealization.toFiniteRealization_heckeDeterminantTwist` identifies
   with the finite realization of the twist. The same holds for the twist of
   `T'`. `OperatorRealization.Equivalence.hasCentralCharacter` transports the
   first central character along `e`. The central character of the second twist
   is unique, so
   \[
     \|\cdot\|^{z(r+1)}\chi=\|\cdot\|^{z'(r+1)}\chi'.
   \]
   [Central-character transport](../../Automorphic/CuspidalOperatorUnitaryMultiplicityOneReduction.md)

3. **Evaluation on the positive split centre.** For \(a\in\mathbb R_{>0}\),
   `PositiveRealIdeles.full F a` is the idele with every archimedean component
   \(a\) and every finite component \(1\). It satisfies
   `IsPositiveArchimedeanScalar` by `isPositiveArchimedeanScalar_positiveRealIdeles`.
   Choose a function and a point at which the evaluation of `T` is nonzero
   (`exists_evaluate_ne_zero`). Then the central-character evaluation formula
   `centralCharacter_evaluate` and split-centre triviality give
   \(\chi(a)=1\). The same argument gives \(\chi'(a)=1\). With \(a=e^t\)
   (`PositiveRealTorus.expUnit t`), `NormPowerTwist.normPower_full_expUnit`
   evaluates \(\|e^t\|^{z}=\exp(z[F:\mathbb Q]t)\). So the identity of step 2
   at \(e^t\) reads
   \[
     \exp(zNt)=\exp(z'Nt)\qquad(t\in\mathbb R),\qquad N=[F:\mathbb Q](r+1).
   \]
   [Norm powers on the split centre](CuspidalNormPowerTwist.md)

4. **The exponent.** The function \(t\mapsto\exp(wt)\) on \(\mathbb R\) has
   derivative \(w\) at \(0\). Equal functions have equal derivatives, so
   \(zN=z'N\). Since \([F:\mathbb Q]\ge 1\) (`Module.finrank_pos`) and
   \(r+1\ge 1\), \(N\neq 0\) and \(z=z'\). The imaginary part is recovered as
   well as the real part, because the comparison uses the complex values of the
   central characters, not their absolute values.

5. **The untwisted classes.** After \(z=z'\) the two twists use the same
   determinant character. `CuspidalCommonSplitCentreTwist.isoClass_eq_of_twist_eq`
   cancels it: it conjugates the full operator actions of both twists by the
   twist equivalences and obtains an equivalence of `T` and `T'`. This gives
   `T.isoClass = T'.isoClass` and hence the equality of the positive-rank classes.
   [Twist cancellation](CuspidalCommonSplitCentreTwist.md)

## Correspondence with the sources

Jacquet–Shalika II state Theorem (4.4) for full cuspidal representations. On
printed p. 808 the \(\sigma_j\) and \(\tau_j\) are arbitrary automorphic
cuspidal representations of \(\mathrm{GL}(r_j,\mathbb A)\) and
\(\mathrm{GL}(s_j,\mathbb A)\). The pairs \((\sigma,P)\) and \((\tau,Q)\) are
associate when a permutation \(\phi\) satisfies \(s_j=r_{\phi(j)}\) and
\(\tau_j\simeq\sigma_{\phi(j)}\). Theorem (4.4) on printed p. 809 concludes from
equal unramified components outside a finite set that the pairs are associate.
In the Library this matching of full classes is
`Langlands.Global.cuspidalInducingDataRigidity`. Each matched pair is an
equality of `PositiveRankCuspidalClass` values.
[Inducing-data rigidity proof](CuspidalInducingDataRigidityProof.md)

Getz–Hahn state Theorem 10.7.2 (printed p. 287) for inducing data
\((\sigma,\lambda)\). Each \(\sigma_i\) is a cuspidal automorphic representation
of \(A_{\mathrm{GL}_{n_i}}\backslash\mathrm{GL}_{n_i}(\mathbb A_F)\), and
\(\lambda\in\mathbb C^k\). The conclusion is a permutation \(\tau\) with
\(\sigma_i\simeq\sigma'_{\tau(i)}\) and \(\lambda_i=\lambda'_{\tau(i)}\). Getz–Hahn
cite Jacquet–Shalika's Theorem 4.4 for it. Before Theorem 10.7.5 (printed
p. 288) they write a cuspidal \(\pi_i\) as \(\pi_i(g)=|\det g|^{\lambda_i}\pi_i^1(g)\)
with \(\pi_i^1\) the unique cuspidal representation trivial on
\(A_{\mathrm{GL}_{n_i}}\). So a block \((\sigma_i,\lambda_i)\) has full cuspidal
class \(\sigma_i|\det|^{\lambda_i}\). In the statement, `T` plays the part of
\(\sigma_i\), `IsTrivialOnSplitCentre` that of triviality on
\(A_{\mathrm{GL}_{n_i}}\), and \(z\) that of \(\lambda_i\).

Apply this theorem to each pair \(i\mapsto\tau(i)\) matched by Jacquet–Shalika's
form. It turns the equality of the full classes
\(\sigma_i|\det|^{\lambda_i}\) and \(\sigma'_{\tau(i)}|\det|^{\lambda'_{\tau(i)}}\) into
Getz–Hahn's conclusion \(\sigma_i\simeq\sigma'_{\tau(i)}\) and
\(\lambda_i=\lambda'_{\tau(i)}\). Getz–Hahn give no proof of Theorem 10.7.2
beyond the citation, so this step is not written out there. The Lean proof
carries it out through the central character on the positive split centre, as
above.

- H. Jacquet and J. Shalika, *On Euler Products and the Classification of
  Automorphic Forms II*, Amer. J. Math. **103** (1981), 777–815: the definition
  of associate pairs, printed p. 808 (PDF p. 33); Theorem (4.4) and its proof,
  printed p. 809 (PDF p. 34). Registered source `jacquet-shalika-1981-euler-ii`,
  SHA-256 `4d3f68841a558631a1624482d497665c2b52059bb9e0b7333948b8d1610b57d8`.
- J. R. Getz and H. Hahn, *An Introduction to Automorphic Representations*,
  Graduate Texts in Mathematics 300, Springer (2024): Theorem 10.7.2 and
  Corollary 10.7.3, printed p. 287 (PDF p. 299); the decomposition
  \(\pi_i=|\det|^{\lambda_i}\pi_i^1\) before Theorem 10.7.5, printed p. 288
  (PDF p. 300). Registered source `getz-hahn-2024-automorphic-representations`,
  SHA-256 `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.

## Checks

The module compiles with no errors and no warnings. The theorem has the
universe parameter `u` and depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`.
