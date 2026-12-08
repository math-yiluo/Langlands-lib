# Haar measure in signed norm-one parabolic coordinates

Let \(P_0\) be the isotropic-line stabilizer in the signed norm-one group, with
\(N\) its unipotent radical and \(M\) the compact Levi subgroup with unit line
magnitude. Write \(a_t\) for the split family `harrisRealLeviSplit`, parametrized
by the additive real line. The Witt Levi in \(P_0\) is the subgroup fixed by the
parabolic retraction. The isomorphism `harrisNormOneWittLeviProduct` identifies
this subgroup with \(\mathbb R\times M\) by \((t,m)\mapsto a_t m\).

The inverse coordinates come from `harrisNormOneParabolicProduct`. The
retraction sends \(a_t n m\) to \(a_t m\), so its fixed points have trivial
radical coordinate. The split family commutes with the retraction image
by `harrisRealLeviSplit_commute`, which makes the Levi coordinate map a
group homomorphism. Normality of \(N\) allows the identity
\(a_t m n = a_t(m n m^{-1})m\), giving the homeomorphism
`harrisNormOneLeviUnipotentProduct` in Levi and radical order.

The product of left Haar measures on the Levi and radical is preserved by
left translation in these coordinates. Translation by \((l_0n_0)^{-1}\)
first sends \(l\) to \(l'=l_0^{-1}l\) and then sends \(n\) to
\((l'^{-1}n_0^{-1}l')n\). The theorem `measurePreserving_leviUnipotentShift`
proves this invariance by Fubini, using left Haar invariance on both
factors. The homeomorphism transports finiteness on compact sets and
positivity on nonempty open sets. Together these give
`isHaarMeasure_map_harrisNormOneLeviUnipotentProduct`.

The map `harrisNormOneIwasawaMul` sends \((t,m,n,k)\) to \(a_t m n k\) in
the signed norm-one group, where \(k\) belongs to its compact subgroup.
The line stabilizer is closed and the parabolic times the compact subgroup
covers the group. Applying `exists_pos_eq_smul_map_hom_mul_prod` gives
`exists_pos_eq_smul_map_harrisNormOneIwasawaMul`. For any left Haar measures
on the four factors, their product pushforward is a positive scalar multiple
of the ambient left Haar measure.
