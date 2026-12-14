# Local orbital transfer on the split locus in rank two

`kpRankTwoSplitTransfer` proves [KPRankTwoSplitTransferStatement](KPRankTwoSplitTransfer.md).
Fix the covering Schwartz–Bruhat test and a center $(a,d)$ with $a^2-d\ne0$,
$d$ a nonzero square and $B_n(a,d)=0$. One linear Schwartz–Bruhat test works
throughout a neighborhood of $(a,d)$ for all matrices with regular semisimple
$n$-th power and every regular right-invariant quotient measure. The proof uses
only the split and nonvanishing conditions on the center. In particular it
allows the two powers to agree there. The orbital identity itself is required
only at regular powers.

## Descent with compact conjugation

Write $D(t)$ for the diagonal with entries $t$, $U$ for the upper unipotent
radical, $K$ for the integral maximal compact and $m(t)$ for
`kpDiagonalHalfModulus`. Use the product of `orbitalDescentRadicalHaar` and
`standardCompactHaar`. The two expressions compared by `identity` are

$$
 m(t)\int_{U\times K} f(k^{-1}D(t)u k)\,du\,dk,
 \qquad
 m(t^n)\int_{U\times K}\tilde f(\tilde k^{-1}\delta\,s_U(u)\tilde k)\,du\,dk.
$$

Here $s_U$ is `kpBlockRadicalLift`, $\delta$ lies above $D(t)^n$, and
$\tilde k$ is any lift of $k$. Centrality makes this conjugation independent
of the lift. `continuous_act` descends joint continuity through the open
quotient map from the extension. This works with the given local splitting
without a splitting over $K$.

The argument adapts [split Hecke descent](KPSplitHeckeIntegralDescent.md).
For the radical-compact quotient measure, `descent` changes variables by
`twistedRadicalFibre` in the first coordinate, leaving the second coordinate
fixed. `radicalConjugationPushforward` gives the ratio of the half modulus to
the Weyl factor. Multiplication by the Weyl factor therefore gives the displayed
normalization. In `cover_eq`, `kpBlockRadicalLift_conjugation` supplies the same
change of variables in the extension. The centralizer commutes upstairs with
the corrected star lift, so the covering orbit function descends to the quotient.
For regular powers the split centralizer is the diagonal Levi. By
`exists_nnreal_smul_eq_radicalCompactQuotientMeasure` every measure in the
statement is a nonnegative multiple of the reference measure, scaling both
integrals equally.

## Matching the extended values

`projected_test` writes the prescribed anti-genuine average as a finite linear
combination of translates. For the resulting test take $\delta(t)$ to be the
section at $D(t^n)$. The diagonal cocycle formula `steinbergKPCocycle_diagonal`
and `continuous_kpTorusPowerSection` give continuity in $t$, even at a collision.
For regular powers `kpTwistedStarMap_diagonalUnits` identifies this section with
the required star lift.

Each test is left invariant by some open subgroup. For example, on the cover
put $j(t,k)=\tilde k^{-1}\delta(t)\tilde k$. For $t$ near $t_0$ the product
$j(t,k)j(t_0,k)^{-1}$ lies in the subgroup uniformly in $k$, by compactness.
This preserves the integrand for every $u$ since the remaining factor is
independent of $t$. The linear argument uses $j(t,k)=k^{-1}D(t)$. The
valuation is locally constant on units, so the half moduli are locally constant
too. This proves local constancy of both displayed expressions through a collision.

`prescribe` uses the indicator of $D(t_0)K$. Its preimage under the linear
integrand map at $t_0$ contains $(1,1)$ and is open. It is also compact since
$u$ lies in the closed radical and in the compact set
$D(t_0)^{-1} K D(t_0) K K^{-1}$, and the preimage is closed. Its measure is
positive and finite. The half modulus is positive, so scaling this test realizes
the covering value at $t_0$. Local constancy gives equality nearby.

## From roots to invariant pairs

Choose $b^2=d$ and order the roots as $a+b,a-b$. They are distinct units.
`parametrize` uses openness of squaring on $F^\times$ and of the inclusion of
units in $F$. Thus every sufficiently nearby pair has ordered roots in the
chosen torus neighborhood. `diagonalize` computes trace and determinant and
applies `exists_matrix_conj_of_charpoly_eq_of_separable` to the split diagonal.
Finally `kpHeckeIntegralIdentity_of_conj` transports the identity from this
diagonal to every matrix with the same parameters and regular power.
