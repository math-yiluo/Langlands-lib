# A compact-finite seed for complex principal-series Dirac estimates

For each cutoff \(l\), let \(\Delta_l\) be the corresponding corner determinant and
let \(\mu_l\) be the difference of consecutive inducing weights, with the initial
weight measured from zero. The compact profile multiplies the angular polynomial
\(\prod_l \Delta_l^{\max(\mu_l,0)}\overline{\Delta_l}^{\max(-\mu_l,0)}\) by
\(\bigl(\prod_l|\Delta_l|^2\bigr)^m\). The latter factor is invariant under left
multiplication by diagonal phases. It vanishes on the boundary of the upper–lower cell
when \(m>0\).

On the unitary group the angular polynomial agrees with `nzFunction` because its
Gram determinants are one. The upper triangular transformation formula for `nzFunction`
thus identifies the angular character at diagonal phase matrices. The determinant
multiplication formula then gives the same covariance for the entire profile.

Every factor is polynomial in the matrix entries and their conjugates. The degree
filtration gives a finite-dimensional space containing all compact right translates.
`seedVector` is the Iwasawa extension of the profile at the inducing exponents.
The covariance and finite-dimensional translate span imply membership in the
compact-finite smooth principal series. The trailing-minor power supplies
boundary vanishing in this complex matrix construction. The fast-decaying
spherical seed of Bernstein–Krötz, *Smooth Fréchet globalizations of
Harish-Chandra modules*, §12.1.3 and Lemma 12.1 (PDF pp. 54–56), plays
the analogous localization role.
