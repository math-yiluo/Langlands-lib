# Uniform bounds from scalar normalized holomorphy

`kpEisensteinUniformHolomorphyKFinite_of_holomorphy` proves
`KPEisensteinUniformHolomorphyKFiniteReductionStatement`. The implication takes
`KPEisensteinHolomorphyKFiniteStatement` to `KPEisensteinUniformHolomorphyKFiniteStatement`.
The latter supplies the bounds needed to integrate in the group variable. This makes
precise, for sections finite under the archimedean compact preimage, a consequence of the
slowly increasing function formulation in Kazhdan and Patterson, *Metaplectic forms*, §II.1,
p. 109 and the scalar normalization and residue of pp. 111–113.

## Finding a numerator for one section

Fix a section `f` in the restricted space. Apply `kpCoverEisensteinInstance_of_cover` to
`coverEisensteinTheorem`. The first conjunct gives a Fréchet continuation `Ψ` for `f` alone,
using both its section membership and its finiteness. The proof equips the general linear
group scheme with its differential operators and chooses a closed matrix embedding of positive
size starting from the identity representation. This works also in rank zero. A covolume-one
adelic measure supplies the measure parameter of the cover theorem.

Each Fréchet chart supplies scalar meromorphic data by continuous linear evaluation at every
point of the cover. `exists_isMeromorphicOn_of_local` glues these data to give a single regular
domain `V` for all evaluations of `Ψ`. By `eq_of_kpContinuations` the given continuation on
`U` agrees with `Ψ` on `U ∩ V`, using the chamber identity for `f`. There is no comparison
between different sections.

The remaining argument uses the analytic lemmas of `KPEisensteinUniformHolomorphyProof`.
`exists_uniformDenominator_of_frechet` supplies an analytic denominator `a` of nonzero germ
and a numerator `H` with compact bounds, continuous and rationally invariant in the group
variable. The identity `a(ν) Eis ν f = H ν` holds on the local part of `U`. This gives the
third clause. On `U`, scalar continuity supplies pointwise bounds for the quotient.
`regular_of_uniformDenominator` gives uniform holomorphy and recovers continuity and rational
invariance there, giving the first two clauses.

## The two normalizations

For the last two clauses use `isLocallyUniformHolomorphicAt_of_fraction`. If the multiplier
is `p/q` on a dense open set with `q` nonzero there, the normalized numerator and denominator
are `p H` and `q a`. The latter has nonzero germ by density and continuity. Uniform slice
division needs only pointwise local bounds on the quotient in addition to the compact bounds
on the numerator.

* For the shifted product, `exists_analyticAt_normalizingFraction` gives the fraction. In the
  closed positive chamber off the specified hyperplanes the scalar holomorphic extension at
  each group element gives the bound by continuity.
* At the exceptional point the inverse unshifted product agrees on its regular domain near
  zero with an analytic factor by `IsKPAdelicExceptionalCharacter.exists_analyticAt_normalizingFactor`.
  Take `q = 1`. The assumed residue limit at each group element for this same `f` gives the
  bound.

The two regular domains are obtained by intersecting `U` with the open dense sets of
analyticity of the respective factors. All these estimates concern the chosen section and
use no equivariance of the residue under translations.

The proof is stated first for a fixed cover and character in
`kpEisensteinUniformHolomorphyKFinite_of_scalar_on_cover`. Only scalar holomorphy
for that same cover and character enters the argument. This permits its use when
scalar holomorphy has been deduced from divisor pairing in a particular rank.
