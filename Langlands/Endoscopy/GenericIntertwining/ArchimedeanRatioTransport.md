# Transport within a chamber of smooth ratio integrals

Fix a common source parabolic pair $S$ and compact labels $i,j,\ldots$. A
label $i$ gives a parabolic pair $P_i$ and a compact representative $a_i$
transporting the Levi and split part of $S$. For a Hilbert representation
$\sigma$ of the zero Levi of $S$, let $I_i(t)$ denote the normalized smooth
induction of $a_i\sigma$ at exponent $a_it$. In an `IntegralSystem`, the
normalized ratio operator $T_{ij}(t):I_i(t)\to I_j(t)$ is obtained from the
integral for the exact ratio $a_j a_i^{-1}$, with target identified by
`ratioOperator`. The algebra here implements the transport of normalized
same-Levi integrals in the calculation of AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Appendix A.6, proof of Proposition 1.7.2, pp. 151–152
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

## Equal-chamber transport

For two labels in the same chamber, `empty_of_same` and `carries_of_empty`
show that the lift carries the parabolic, using the mass-one quotient
measure and its change-of-variables law. In this case
`RatioIntegral.Trivial.translation` is the `leftFamily` of the ratio,
which is constant in the compact picture. The parameter domain is all of
the split dual. By `normalizes_translation` it is a normalization of the
prescribed integral: on the initial domain the mass-one integral is
translation, the scalar equals one on a nonempty open set, and the proof
compares the coefficient families by meromorphic uniqueness. After the
identification of target data, `IntegralSystem.chamberTransport` is this
operator at a specified twist, with formula
\[
   C_{ij}(t)F(g)=F(g a_j a_i^{-1}).
\]
The multiplication on the right is due to the convention $F(g)=f(g^{-1})$.

`Normalization.extendTranslations` replaces the chosen family for each
equal-chamber pair by this entire family and leaves the others unchanged.
It keeps the earlier regular domains and agrees with the earlier operators
on them. In `extendTranslations_eq` the two families agree meromorphically
with the same scaled integral, so `Normalizes.eq_of_mem` specializes them at
any point where both are regular, using the continuity in `RegularOnImaginary`.

## Consequences on common regular domains

* `Normalization.product_three` gives
  $T_{kl}(T_{jk}T_{ij})=T_{il}$ where the three factors and the direct
  operator are regular. No hypothesis concerns regularity of the intermediate
  product $T_{ik}$. At imaginary twists the two successive applications of
  `Normalization.product` give the equation. Meromorphic composition of
  the tested matrix coefficients uses admissibility of the two intermediate
  inducing data; `Tested.eq_of_imaginary` extends the identity to the common
  regular domain on all smooth sections, using the continuity at those points.
* `Normalization.conjugation` gives
  $C_{jj'}T_{ij}=T_{i'j'}C_{ii'}$ if $i,i'$ are in the same chamber and $j,j'$
  are in the same chamber. It needs regularity of $T_{ij}$ and $T_{i'j'}$ only.
  Replace the transports by the appropriate entries of the extended system.
  At imaginary twists both compositions are $T_{ij'}$ in that system.
  Meromorphic composition and the same uniqueness argument compare the
  two paths on their common regular domain without specializing $T_{ij'}$
  there.

These constructions use the hypotheses of `IntegralSystem`; they do not
identify its scalar normalizations or measures for specific classical data.
The transports use exact ratios and include no epsilon or lift multiplier.
