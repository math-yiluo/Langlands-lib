# Exponential derivatives on the Cartan rho-cover

The regular locus and the locus avoiding noncompact imaginary root walls
are open because each is specified by finitely many nonvanishing
conditions on continuous root characters. The lifted exponential
identifies each translated exponential curve with its expression in the
\(\rho\)-cover. This shows that invariant derivatives and their
Schwartz seminorms on an open set depend only on the restriction to that
set.

`contDiffAt_rhoCoverExpChart` transports smoothness at the center of the
translated exponential coordinates to any point of an exponential
chart lying over the smoothness domain. Additivity of the lifted
exponential then identifies a directional derivative in a chart with
the invariant derivative along the translated curve.
`iteratedFDeriv_rhoCoverExpChart_apply` iterates this identity in the
order of the derivative word.

`dense_rhoCoverRegularSet_preimage_expChart` pulls regular density back
to the exponential coordinates. The projection of the translated
lifted exponential to the Cartan subgroup is open, by the local
exponential parametrization at the identity and translation.
