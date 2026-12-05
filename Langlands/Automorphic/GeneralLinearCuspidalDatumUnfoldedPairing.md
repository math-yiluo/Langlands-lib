# The unfolded pairing of a cuspidal datum with a constant term of `L²([GL_n])`

The module `Langlands.Automorphic.GeneralLinearCuspidalDatumUnfoldedPairing` works in the
namespace `Langlands.Automorphic.DiscreteHeckeIsolation`. It defines the objects in which the
inner product of a pseudo-Eisenstein packet of a cuspidal datum of `GL_{r+1}` with a vector of
canonical `L²([GL_{r+1}])` is unfolded. Write `GL_{r+1}` for the group scheme
`GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)` and `G¹` for its norm-one
adelic group `normOneSubgroup F GL_{r+1}`.

## Definitions

- `generalLinearParabolicRationalNormOne F r P`, for a proper rational parabolic `P`
  (`ProperRationalParabolic`), is the subgroup of `G¹` of the principal norm-one points
  (`rationalNormOneSubgroup`) that lie in the adelic points
  `AdelicSubgroupPoints.adelicPoints F GL_{r+1} P.val.val` of the subgroup functor of `P`. These
  are the rational points `P(F)`. Every rational point of `GL_{r+1}` has norm one by the product
  formula, so this is all of `P(F)`, although the definition does not need this.
- `isDiscrete_generalLinearParabolicRationalNormOne` proves that this subgroup is discrete, since
  it lies in the discrete subgroup `rationalNormOneSubgroup` (`isDiscrete_rationalNormOneSubgroup`).
  The discreteness is what `LeftCosetSpace.fundamentalDomain` needs to give a measurable
  fundamental domain of `P(F)` in `G¹`.
- `cuspidalDatumNormOneProfile d hd φ h₀ g`, for `d : Fin k → ℕ` with
  `hd : ∑ j, (d j + 1) = r + 1`, a function `φ` on `GL_{r+1}(𝔸)` and a profile
  `h₀ : (Fin k → ℝ) → ℂ`, is `h₀(proj H(x)) φ(x)` at the image `x` of `g ∈ G¹` under the matrix
  comparison `GeneralLinearGroupPoints.adelicHomeomorph F (r + 1)`. Here `H = cuspidalDatumHeight d hd`
  is the height vector of the block parabolic of the shape `cuspidalDatumShape d hd` and
  `proj = cuspidalDatumCentreProjection d`. It is the summand of the pseudo-Eisenstein packet
  `cuspidalDatumPacket d hd φ h₀`, which sums `h₀(proj H(γx)) φ(γx)` over
  `γ ∈ P(F) \ GL_{r+1}(F)`.
- `cuspidalDatumUnfoldedIntegrand d hd P y φ h₀ g` is the complex conjugate of
  `cuspidalDatumNormOneProfile d hd φ h₀ g` times `y_P(g)`. Here `y_P` is the constant term of
  `y` along `P` in the form used by `HasVanishingStandardBlockL2ConstantTerm`:
  `properParabolicPositivePeriod` of the representative `(canonicalL2Equiv F _).symm y`, with
  `parabolicDynamic`, `isConnectedReductive_generalLinear` and the canonical split component
  `canonicalTorus`, `canonicalComponent`. It is the period of the representative over the
  rational quotient of the unipotent radical of `P`, for its mass-one quotient measure.

## Origin

The definitions are derived and internal: they make the unfolding in the proof of Theorem II.1.12
of C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge
University Press, 1995 (`moeglin-waldspurger-1995-spectral-decomposition`, file
`06.1_pp_78_100_Definitions.pdf`, pp. 99–100) explicit. There the scalar product of `f ∈ L²` with
a pseudo-Eisenstein series `θ_φ` is written as an integral over `P(k)U(𝔸)Z_G \ G` of `f_P` against
`φ`. In the Library's normalization the quotient by the positive split centre is replaced by the
norm-one group `G¹`, and the integral over `P(F) \ G¹` is taken over the fundamental domain
`LeftCosetSpace.fundamentalDomain` of `P(F)`, as in the module
`Langlands.Global.AdelicParabolicPeriodVanishing`. The integral over `P(F)U(𝔸) \ G¹` of a
`U(𝔸)`-invariant function equals its integral over `P(F) \ G¹`, because the quotient
`U(F) \ U(𝔸)` carries a mass-one measure. The integrand above therefore uses `P(F) \ G¹`
directly.
