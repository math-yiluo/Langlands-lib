# Coherence of the canonical exchange on the strict target

The strict target square of [the Fourier trait restriction](FourierTraitRestriction.md) has a
canonical exchange map for all derived complexes and commutative condensed coefficients. The
identities in this module apply to every projection `p` and trait map `b` of that square. They
are used in the two Cartesian restrictions of Laumon (1987), (2.3.2.1)(iii) and (2.3.3.1)(iii).

For `isFourierStrictExchangeEquivariant`, paste the square of the lifted Galois automorphism
with the restriction square. The automorphisms fix the two maps from the strict charts to the
arithmetic schemes. These equalities identify the outside square with the original
restriction square and supply the pullback composition isomorphisms in
`baseChangeMap_app_paste_of_eq`.

The nearby-cycles model on the strict target is `selfNearbyModel` for the chosen geometric
generic and special points. The specialization equations are
`isFourierTargetSpecializationCompatible`, for every morphism of complexes on the strict
trait, and `isFourierTargetSpecializationEquivariant`, for an action on any such complex.
They apply the specialization lemmas of `SelfModelBaseChange` to the two point maps and to
the lift of the strict Galois automorphism to that model.

`isFourierStrictExchangeCoefficientCompatible` applies `baseChangeMap_app_extendScalars` to the
strict restriction square. It gives the coefficient equation with the canonical pushforward
mates. `isFourierStrictExchangeCoherent` assembles these identities, using specialization
naturality at the exchange map and specialization equivariance at the two arithmetic actions.

The unfolded statements agree with the conclusions of these lemmas only up to unfolding of
instances and of the strict chart abbreviations. Local tactics carry each conclusion to its
goal. The Galois equation uses `castWithOpaque` from
[`AbstractDefinitionalEquality`](../../Tactic/AbstractDefinitionalEquality.md), with the
derived functors, `leftDerivedUpperStarCompOfEq` and `baseChangeMap` as parameters of the
conversion. For the specialization equations, both types are rewritten with private
definitions `appR`, `mapR`, `compR` and so on that wrap the category projections. The kernel
then compares the arguments of a projection before unfolding it. The coefficient equation wraps
only the outermost differing projections, one layer per ascription.
