# The restricted summed comparison of Arthur §6.4

`Langlands.Endoscopy.Tempered.arthurSummed` proves
[`ArthurSummedStatement`](ArthurSummedStatement.md). The proof uses the spectral
identities, local expansions and vanishing hypotheses supplied by the three
structures in that statement. It does not construct the global pairs or prove the
underlying trace formula identities.

For component data `C` and a finite set `T`, the common goal is to show that for
every test function \(f\),
\[
  \operatorname{signedSum}(T,f) =
  \sum_{x\in T}\varepsilon^G_\psi(x)
    \bigl(f'_G(\psi,s_\psi x)-f_G(\psi,x)\bigr)=0.
\]
The order of subtraction and the set \(T\) both matter. Arthur prints (6.4.2)
with an elliptic index set. For the exceptional families the statement uses the
full group, as in (4.5.16) of Corollary 4.5.2.

## The elliptic set for \(r>1\)

`EllipticPair.signedSum_eq_zero` uses Lemma 5.2.1, which equates the spectral
side (5.2.7) to \(c\) times the signed sum on the elliptic set, with \(c>0\).
It passes this equality and the nonvanishing of \(c\) in \(\mathbb C\) to
[`SpectralSide.vanishing`](SupplementaryVanishing.md).

That theorem implements the supplementary expansion in the proof of Lemma 5.4.3.
For a decomposable test, genericity, factorization and the two local expansions
let `PlaceExpansion.signedSum_prod_eq` group the terms by the classes of
\((M_v,\pi_v,r_v(x))\), as in (5.4.10). Regularity gives \(r_v(x)\ne 1\) for
every elliptic \(x\). By `TrivialOnlyAtOne` such a triple cannot represent a class
of the form \((M_v,\sigma_v,1)\), so its class cannot contribute to the coefficient
at any such index. The assumed `SupplementaryVanishing` (Corollary 3.5.3) now
forces each spectral piece to vanish. Every test occurs in a compatible family,
so canceling \(c\) yields the required identity for all tests.

## The doubled parameter and its companion

When \(q=r=1\), `DoubledPair.lhs_eq_signedSum` uses genericity and
\(T=\{x_1\}\) to rewrite (5.2.13), the right side of Lemma 5.2.2, as
\(\tfrac18\operatorname{signedSum}(T,f)\). Applying `SpectralSide.vanishing`
with this scalar gives both conclusions of `DoubledPair.vanishing_all`.
The second gives `DoubledPair.signedSum_eq_zero` for the original pair.
The first says that **each** piece vanishes, so it applies separately to the
companion term (5.2.12) as in Lemma 5.4.4.

`DoubledPair.companion_generic` uses `univ_eq` to show that every component of
\(G^\vee\) equals \(x_1^\vee\), including the identity. Its distinguished element
is therefore the identity and its sign character takes the value one everywhere.
For any companion test \(g\), `DoubledPair.companion_signedSum_eq_zero` chooses a
family above it by `memberV_surjective`. The vanishing companion piece gives
\[
  \tfrac18\bigl(g^M(\psi_1)-g_{G^\vee}(\psi,x_1^\vee)\bigr)=0.
\]
The full signed sum reduces to one difference. `endo_eq_levi` identifies the
endoscopic term with \(g^M(\psi_1)\), so canceling \(1/8\) proves the result.

## The exceptional families (4.5.11) and (4.5.12)

`ExceptionalPair.signedSum_eq_zero` substitutes the two assumed vanishings into
(4.5.13). Associativity and `Finset.mul_sum` pull the constant \(i_\psi\) out of
the sum. The operator term comes first in (4.5.13), so
[`ComponentTerms.sum_op_sub_endo`](ComponentSum.md) gives
\[
  0 = C_\psi\bigl(i_\psi\,(-\operatorname{signedSum}(\mathcal S_\psi,f))\bigr).
\]
Since \(C_\psi>0\) and \(i_\psi\ne0\), both scalars remain nonzero in
\(\mathbb C\). Cancellation gives (4.5.16) with the sign character and
\(s_\psi\) still present. This step needs no genericity hypothesis.

## From signed sums to restricted comparisons

`arthurSummed` applies
[`ComponentTerms.summedOn_of_vanishing`](ComponentLocalization.md) to all four
vanishing results. For generic data `signedSum_of_generic` removes the sign and
the shift by \(s_\psi\). Given a localization at the same set, `Localization.summed`
evaluates the identity at the specified global test and reindexes along the
component bijection. This gives `RestrictedComparison.Summed` for each such
comparison.

The source is J. Arthur, *The Endoscopic Classification of Representations.
Orthogonal and Symplectic Groups* (2013), §6.4, pp. 330–331, with Lemmas 5.2.1
and 5.2.2 on pp. 264 and 267, Lemmas 5.4.3 and 5.4.4 on pp. 290–294, and the end
of Proposition 4.5.1 and Corollary 4.5.2 on pp. 208–212. The registered PDF
`arthur-2013-endoscopic-classification` has SHA-256
`a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
