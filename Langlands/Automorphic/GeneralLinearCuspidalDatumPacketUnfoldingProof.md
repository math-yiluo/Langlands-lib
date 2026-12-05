# Unfolding a cuspidal-datum packet against `L²`

In the namespace `Langlands.Automorphic.DiscreteHeckeIsolation`,
`generalLinearCuspidalDatumPacketUnfolding` proves
[`GeneralLinearCuspidalDatumPacketUnfoldingStatement`](GeneralLinearCuspidalDatumPacketUnfoldingStatement.md).
The proof obtains a square-integrable absolute majorant for the packet, unfolds against a
measurable representative of any canonical `L²` test vector, and uses the mass-one radical
average to obtain the prescribed constant term. The measure factor in the statement is `c = 1`.

## Convergence and the canonical class

Write `G = GL_{r+1}`, let `P` be the standard parabolic of the datum, and write `b` for the
section `φ` multiplied by the projected height profile `h₀`. The block section is automorphic
in the parabolic-quotient model and cuspidal along `P` by
`generalLinearCuspidalDatumSectionCuspidal`. The relative split height coordinates identify the
profile with a smooth compactly supported function on the relative parameter space. Mellin
inversion identifies its weighted section with `b`, and the shifted wave packet identity
identifies the rational periodization of `b` with `cuspidalDatumPacket`.

At a real exponent in the convergence region, `eisensteinGlobalMajorant` supplies a bound for
each Eisenstein summand by a summable coefficient times a fixed power of the adelic height.
The imaginary height powers in the Mellin integral have norm one. Multiplying the coefficient
bound by the integral of the norm of the Mellin coefficient therefore gives a summable bound
for the terms of the packet at each point. The height is bounded on compact neighborhoods,
which gives continuity of both the periodization and the periodization of `‖b‖`.
The parabolic-quotient invariance of `b` gives rational invariance of these periodizations.
For invariance under the canonical positive centre, a central lift to the Levi has trivial
half modulus and leaves the relative height coordinates fixed. Triviality on the block
positive split centres then gives invariance of `b` and its periodization.

The periodization of `‖b‖` is a continuous rational function with polynomial growth in height.
Use it as the test function in `integrable_parabolicQuotient_compactSplitProfile`. The
restriction of `b` to the norm-one Levi, relative split component, and compact factor
separates into the inducing section times the compact profile. The cuspidality of the
inducing section gives uniform weighted bounds on its compact slices. This proves
integrability of `‖b‖` times its absolute periodization over the parabolic quotient of the
norm-one group. Unfolding one factor of the square then shows that the absolute
periodization belongs to `L²` on the rational quotient. The packet belongs to `L²` by
pointwise domination.

The positive rational quotient has the pushforward of the norm-one rational quotient
measure. The centre-invariant packet descends continuously to this positive quotient, and
its square integrability transports along the quotient map. Applying `canonicalL2Equiv`
to its `Lp` class gives the canonical vector `v` and the required
`IsCanonicalGeneralLinearFormClass`.

## Unfolding and averaging

For any canonical `L²` vector `y`, use the strongly measurable representative of
`(canonicalL2Equiv F G).symm y` and pull it back to the norm-one rational quotient.
The pullback `Y` is measurable and in `L²` by the same pushforward measure identity.
The canonical inner product becomes the integral of the conjugate of the packet times
`Y`. The absolute periodization of `b` times `|Y|` is integrable by Hölder's inequality.
This gives the absolute integrability hypothesis of `integral_unfold`. The rational
cosets are reindexed in the norm-one group, where the translates of an ambient rational
fundamental domain form a fundamental domain for the rational parabolic subgroup.
Unfolding gives the integral of `conj b · Y` on that parabolic quotient.

Let `D` be a rational parabolic fundamental domain in the norm-one group, and `C` a
rational fundamental domain in the adelic unipotent radical. On `D × C`, use the product
of restricted norm-one Haar and the restricted radical Haar normalized by `vol(C) = 1`.
Conjugation by the rational parabolic preserves the radical lattice and its normalized
Haar. Applied to measurable indicators, `FibreAverage.setLIntegral_fibreAverage` shows
that `(x,u) ↦ [u x]` pushes the product measure to the parabolic quotient measure.
Fubini thus integrates the radical average of `conj b · Y` over `D`. Invariance of `b`
under the adelic radical pulls `conj b(x)` outside that average. The integral over `C`
agrees with `subgroupPositivePeriod` of the representative of `y` on the radical quotient.

The block-shape equality identifies the rational parabolic subgroup and the radical
functor with those in `cuspidalDatumUnfoldedIntegrand`. Hence the average is integrable
on the stated fundamental domain and gives its prescribed integral. The pushforward
identity for the canonical measure and the radical normalization both use the same
quotient measures as the integrals in the statement, yielding `c = 1`.

## Literature

C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*,
Cambridge University Press, 1995, `moeglin-waldspurger-1995-eisenstein-definitions`,
`06.1_pp_78_100_Definitions.pdf`. The proof of II.1.10 (printed pp. 95–98, PDF pp. 18–21)
bounds the sum of absolute values and unfolds one factor of its square, using Levi
cuspidal decay. The proof of II.1.12 (printed pp. 99–100, PDF pp. 22–23) unfolds the
pairing and averages over the radical. The Lean proof implements these steps with the
Library's height majorant, compact split profile integrability, and norm-one quotient
measure.
