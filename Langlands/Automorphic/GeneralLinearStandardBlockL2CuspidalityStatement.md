# `L²` cuspidality of `GL_n` along the standard block parabolics

The module `Langlands.Automorphic.GeneralLinearStandardBlockL2CuspidalityStatement` works in the
namespace `Langlands.Automorphic.DiscreteHeckeIsolation`. It defines the predicate
`HasVanishingStandardBlockL2ConstantTerm` and states the proposition
`GeneralLinearStandardBlockL2CuspidalityStatement`. It does not prove the proposition.

## Standard block parabolics

An ordered block shape `B : GeneralLinear.BlockShape (r + 1)` is a number `B.length` of blocks
with positive sizes `B.size j` adding up to `r + 1`. Its cut set `B.cuts` is the set of interior
block boundaries. The weight `standardBlockWeight B.cuts` gives a coordinate `i` the negative of
the number of cuts before `i`, that is, minus the number of the block of `i`, counted from `0`
(`standardBlockWeight_on_index`). The subgroup functor
`GroupScheme.GeneralLinear.blockParabolic (Fin (r + 1)) F e` consists of the invertible matrices
whose `(i, j)` entry vanishes whenever `e i < e j`. For the standard weight this is the upper block
triangular parabolic `P_B` of `GL_{r+1}`: the entries below the diagonal blocks vanish. Refining
`B` enlarges its cut set and shrinks `P_B`. The shape with all cuts gives the upper triangular
Borel subgroup. The shape with one block gives the whole group.

## The predicate

Let `F` be a number field, `r : ℕ`, and `y` a vector of canonical `L²([GL_{r+1}])` (`Lp ℂ 2` of
`RestrictionSplitCentre.canonicalMeasure`). Write `φ = (canonicalL2Equiv F _).symm y` for the
same class on the positive rational quotient of the canonical split torus and component
(`canonicalTorus`, `canonicalComponent`). `HasVanishingStandardBlockL2ConstantTerm F r y B` holds
when, for every proper rational parabolic `P` of `GL_{r+1}` (`ProperRationalParabolic`) whose
subgroup functor is `blockParabolic (Fin (r + 1)) F (standardBlockWeight B.cuts)`, the function

`g ↦ properParabolicPositivePeriod F GL_{r+1} parabolicDynamic hG (canonicalTorus F _)
(canonicalComponent F _) P φ g`

on the norm-one adelic group `normOneSubgroup` vanishes for Haar almost every `g`. The period is
the integral of `φ(u g)` over the rational quotient `U_P(F) \ U_P(𝔸)` of the unipotent radical of
`P`, for its mass-one measure: the constant term `y_P(g)` of `y` along `P_B`.

When `B` has one block, `P_B` is the whole group. No proper parabolic has it as subgroup functor,
so the predicate holds trivially.

## The statement

`GeneralLinearStandardBlockL2CuspidalityStatement`: let `F` be a number field whose additive adele
quotient is compact, `r : ℕ`, and `y` a vector of canonical `L²([GL_{r+1}])`. If
`HasVanishingStandardBlockL2ConstantTerm F r y B` holds for every ordered block shape `B` of
`r + 1`, then `y` lies in `canonicalFullAEL2CuspidalSubmodule F GL_{r+1}
centralSplitTorusCharacter parabolicDynamic (isConnectedReductive_generalLinear F (Fin (r + 1)))`.
By `mem_canonicalFullAEL2CuspidalSubmodule_iff`, this membership means that for every proper
rational parabolic `P`, standard or not, the period of `φ` along `P` converges and vanishes for
almost every `g` in `normOneSubgroup`.

## Mathematical origin

This is a derived statement: cuspidality may be tested on the standard parabolic subgroups. In
J. Arthur, *Eisenstein series and the trace formula* (Corvallis 1977, Part 1, Proc. Sympos. Pure
Math. 33 (1979); `arthur-1979-eisenstein-series-trace-formula`), p. 256 (PDF p. 249), the
cuspidal spaces `ℋ_{P,cusp}` are defined by the vanishing of the constant terms along the
parabolic subgroups `Q ⊊ P`, and the cusp forms `ℋ_{G,cusp}` of p. 257 are the case `P = G`.
Mœglin and Waldspurger test cuspidal components on the standard parabolic subgroups only
(*Spectral decomposition and Eisenstein series*, 1995,
`moeglin-waldspurger-1995-spectral-decomposition`, file `05.3_pp_40_48_Cuspidal_components.pdf`,
I.3.4, pp. 45–47).

The two definitions agree for the following reason. Every parabolic subgroup of `GL_{r+1}`
defined over `F` is the stabilizer of a flag of subspaces of `F^{r+1}`, hence is conjugate under
`GL_{r+1}(F)` to a standard upper block parabolic. If `P' = γ P γ⁻¹` with `γ ∈ GL_{r+1}(F)`, then
the constant term of a left `GL_{r+1}(F)`-invariant function along `P'` at `g` equals its constant
term along `P` at `γ⁻¹ g`, by the change of variables `u ↦ γ u γ⁻¹` from `U_P` to `U_{P'}`, which
preserves the mass-one measures. So the constant terms along `P'` vanish almost everywhere when
those along `P` do. The almost-everywhere convergence in the cuspidal locus holds for every `L²`
class and every proper rational parabolic: it is the first part of
`GroupSchemeParabolicL2ClosednessStatement` (module
`Langlands.Automorphic.GroupSchemeParabolicL2ClosednessStatement`), which the module
`Langlands.Automorphic.GroupSchemeParabolicL2ClosednessProof` proves.

In the Library, `exists_properRationalParabolicRadicals_eq_comap` (module
`Langlands.Automorphic.GeneralLinearParabolicCuspidalComparisonProof`) states the conjugacy for
the unipotent radicals of proper rational parabolics of `GL_n`: each is the inverse image of a
block unipotent subgroup functor, for a weight with a strict increase, under a rational inner
automorphism. The same module proves `generalLinearParabolicCuspidalComparison`, the comparison
of all-proper-parabolic cuspidality with the vanishing of the standard maximal-block constant
terms for continuous functions on the rational quotient. The present proposition is the analogue
for `L²` classes and almost-everywhere vanishing, with the standard block parabolics of all
shapes.
