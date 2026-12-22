# Proof of Levi descent for the global coefficient

`Langlands.Stabilization.Coefficient.coefficientLeviDescent` proves
[`CoefficientLeviDescentStatement`](Levi.md), the coefficient proposition of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2 (2016),
VI.6.2, printed p. 706. The data are two elliptic [global data](Global.md) `A` and `B`
over the same number field, in the order $(\widetilde G,G')$, $(\widetilde M,M')$, both
with reductive matrix models and diagonal Cartans, and with the hypothesis
`LeviCentreRestriction` on the character modules of the two pairs of dual centres.

The proof uses five theorems.

* [`Langlands.Stabilization.Descent.centreLocalization`](../Descent/CentreLocalization.md)
  gives the localization isomorphism of VI.6.1, p. 705.
* [`mwArthurCoefficient`](Comparison.md) proves $k>0$ and rewrites the coefficient as
  $i(\widetilde G,G')=j_G^{-1}\bar a_G^{-1}k(G,G')b_G^{-1}$.
* [`deltaFacts`](Delta.md) proves positivity of the central index
  $b_G=[Z(\widehat{G'})^\Gamma:Z(\widehat{G'})^\Gamma\cap Z(\widehat G)^\Gamma]$
  (`barredCentreOrder`).
* [`arthurDeterminant`](ArthurDeterminant.md) proves positivity of the determinant
  $j_G=j(\widetilde G)$.
* [`automorphismIndices`](Automorphisms.md) proves positivity of
  $\bar a_M=[\mathrm{Aut}_{\widehat M}(M'):\widehat{M'}Z(\widehat M)^\Gamma]$
  (`barredAutOrder`).

## Cohomological cancellations

The private lemma `kerOne_card_eq` unpacks `LeviCentreRestriction ρ σ` into an
equivariant surjection $p:X\to M$ and a finite basis of $\ker p$ permuted by Galois.
These are exactly the hypotheses of `centreLocalization`, which yields an additive
equivalence between the [localization kernels](Centre.md) `kerOne σ` and `kerOne ρ`.
Taking cardinalities gives $|\ker^1(F,Z(\widehat G))|=|\ker^1(F,Z(\widehat M))|$ from the
first restriction and the analogous equality for $G'$ and $M'$ from the second. These are
the first two assertions of the statement (`kernelOrder`). Since
$k(G,G')=|\ker^1(F,Z(\widehat{G'}))|/|\ker^1(F,Z(\widehat G))|$ by definition, they give
$k(G,G')=k(M,M')$, the third assertion.

## Positivity of the Levi factors

The datum of `A` is elliptic (`A.elliptic`), so `iLevi` takes its first branch,
$i_{\widetilde M'}=b_G^{-1}b_M$. Both central indices are positive by `deltaFacts`, so
$i_{\widetilde M'}>0$. The modified factor
$i'_{\widetilde M'}=j_G^{-1}j_M\,i_{\widetilde M'}$ is then positive since both
determinants are positive by `arthurDeterminant`.

## The quotient of the coefficients

`mwArthurCoefficient` applied to `A` and `B` gives
\[
 i(\widetilde G,G')=j_G^{-1}\bar a_G^{-1}k\,b_G^{-1},\qquad
 i(\widetilde M,M')=j_M^{-1}\bar a_M^{-1}k\,b_M^{-1},
\]
with the common value $k=k(G,G')=k(M,M')>0$ from the cancellation above. Substituting
these and $i'_{\widetilde M'}=j_G^{-1}j_M b_G^{-1}b_M$ into
$i(\widetilde G,G')\,(i'_{\widetilde M'})^{-1}\,i(\widetilde M,M')^{-1}$ leaves a rational
identity in $j_G,j_M,b_G,b_M,\bar a_G,\bar a_M,k$. The private lemma `cancelLevi`
proves it by `field_simp`, using that $k$, $j_G$, $j_M$, $b_G$, $b_M$ and $\bar a_M$ are
nonzero. Every determinant and central index cancels, and the result is
\[
 i(\widetilde G,G')\,(i'_{\widetilde M'})^{-1}\,i(\widetilde M,M')^{-1}
 =\bar a_G^{-1}\bar a_M,
\]
with the ratio and sign conventions of the proposition on p. 706. As explained on the
[statement page](Levi.md), the determinant adjustment in $i'_{\widetilde M'}$
supplies exactly the factor needed to cancel $j_G^{-1}j_M$ in the coefficient ratio.
