# Proof of pullback along rational isomorphisms

`Langlands.AbelianScheme.PolarizedFiniteLevel.rationalIsoPolarizationPullback`
proves `RationalIsoPolarizationPullbackStatement` for abelian varieties over
an algebraically closed field. The two varieties and the two presentations
of their duals may differ. The proof adapts the denominator argument in
`RationalPolarizationLawsProof` by using both integral composite identities.

## Isogenies from integral inverse identities

`Langlands.AbelianScheme.isIsogeny_of_inverse_multiple` works over any field.
Suppose $g:A\to B$ and $h:B\to A$ have composites $hg=[m]_A$ and $gh=[m]_B$
for a nonzero integer $m$. By `GroupScheme.multiplicationIsogeny`, the first
composite is finite and the second is surjective. The morphism $h$ is
separated since $B$ is proper over the field. Thus `IsFinite.of_comp` gives
finiteness of $g$. Pullback along the unit of $B$ gives a finite kernel by
`kernel_isPullback_scheme`. The second composite gives surjectivity of $g$
by `Surjective.of_comp`. The field criterion
`GroupScheme.HomIsogeny.isIsogeny_of_finite_kernel_of_surjective_of_field`
now gives all three properties of an isogeny, including flatness. This applies
also when the characteristic divides $m$.

## The integral polarization and its multiplier

Write $\lambda$ for an integral polarization representing $n f$ with $n>0$.
`Rationalization.integralIsoData` gives integral representatives $g$ of $s e$
and $h$ of $t e^{-1}$ with nonzero integers $s,t$ and both integral inverse
identities for $m=st$. The preceding lemma makes $g$ an isogeny.
`dualIntegralInverseData` uses additivity on endomorphisms of each variety
to give the same identities on their duals. Its forward map is $h^\vee$
and its reverse map is $g^\vee$. Applying the lemma in reverse order gives
that $g^\vee$ is an isogeny.

By `isPolarization_integralDualPullbackHom`, $g^\vee\circ\lambda\circ g$
is an integral polarization on $A$. In rational Hom, `comp0_homToHom0` and
`DualWitness.rationalMap_ofHom` identify its image with the composite of
the rationalized maps. Bilinearity of composition and linearity of the dual
map give
$$
(s e)^\vee \circ (n f) \circ (s e)
= s^2 n\,(e^\vee \circ f \circ e).
$$
The proof converts $s^2$ to a natural number using its strict positivity.
Thus $s^2 n$ witnesses the required rational polarization regardless of the
signs of $s$ and $t$. No denominator is inverted in the ground field.
