# Automorphic functions on finite central coverings of adelic groups

The module `Langlands.Covering.CentralCoverAutomorphicForms` defines finite central
coverings of the adelic points `G(𝔸)` of an affine group scheme `G` over a number field `F`,
the lifts of rational points and of unipotent subgroups that come with them, and the
automorphic functions on such a covering. It also defines the Fréchet spaces of smooth
functions of uniform moderate growth on the covering. It contains definitions and the proof
that the Fréchet carrier is a submodule, and no theorem about automorphic forms.

All declarations are in the namespace `Langlands.Covering.CentralCover`. The group-scheme
data (`F`, `G`, the smooth structure `hsmooth`, `hcalc`, the matrix representation `rho`)
are the data of the linear modules `Langlands.Automorphic.GroupSchemeInvariantForms` and
`Langlands.Automorphic.GroupSchemeUniformGrowthFrechet`; the covering is a topological group
`E` (in an arbitrary universe) with a homomorphism `π : E →* AdelicGroupPoints F G`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*,
  Cambridge University Press, 1995, registered as `moeglin-waldspurger-1995-hypotheses-notation`
  (chapter file `05.1_pp_1_18_Hypotheses_and_general_notation.pdf`, PDF page = printed page):
  - I.1.1, printed p.2: the groups considered are finite central coverings `G` of `G(𝔸)`,
    i.e. topological groups with a surjective continuous homomorphism to `G(𝔸)` that is a
    covering map with finite central kernel; the reduction theory of `G(𝔸)` is used on the
    covering through the projection.
  - I.1.3 (1), printed p.3: `G(k)` lifts to the covering (a homomorphic section over the
    rational points is fixed).
  - I.1.3 (3), printed pp.3–4: the adelic points `U(𝔸)` of the unipotent radical of a
    parabolic subgroup lift canonically, compatibly with the lift of `G(k)` on `U(k)`.
- The same book, registered as `moeglin-waldspurger-1995-spectral-decomposition`, chapter
  file `05.2_pp_18_40_Automorphic_forms_growth_constant_terms.pdf` (one-based PDF page =
  printed page − 17): I.2.3 (printed p.24), moderate growth through the projection to
  `G(𝔸)`; I.2.5 (printed p.26), smoothness of functions on the covering; I.2.17 (printed
  p.37), automorphic forms on `U(𝔸)M(k) \ G`.
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  J. Amer. Math. Soc. 37 (2024), registered as
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein`, §7.1, journal pp.210–211:
  the Fréchet spaces of smooth functions of uniform moderate growth with a fixed exponent.

## The covering and its lifts

- `IsFiniteCentralCovering π`: `π` is surjective, `IsCoveringMap π` (Mathlib's covering
  maps, which are continuous), the kernel `π.ker` is a finite set, and `π.ker ≤ center E`.
  This is MW I.1.1. The topology of `E` is a separate instance; the statements that use the
  covering also assume `IsTopologicalGroup E`.
- `IsRationalLift π σ`: `σ : rationalSubgroup F G →* E` satisfies `π (σ q) = q` (MW I.1.3 (1)).
- `IsUnipotentLift π σ N jN`: `jN : N →* E` is continuous for the subspace topology of
  `N ≤ G(𝔸)`, lifts the inclusion (`π (jN u) = u`), and agrees with `σ` on `N ∩ G(F)`
  (MW I.1.3 (3)). It is applied to the images `parabolicUnipotentImage F p iU` of the adelic
  unipotent radicals. For a unipotent group over a number field the agreement with `σ` holds
  for any lift: on `U(F)` the quotient `u ↦ jN(u) σ(u)⁻¹` is a homomorphism into the finite
  central kernel, and `U(F)` is divisible, so it is trivial. MW states the agreement as part
  of I.1.3 (3), and it is kept as a field.

## Smoothness through archimedean slices

The covering carries no manifold structure here. Derivatives in the archimedean directions
are computed on *slices*: functions on `G(F∞) = InfiniteAdelicGroupPoints F G` describing
`φ` near a point. This is the formulation already used for covers of `GL_r` in
`Langlands.Covering.GenuineAutomorphicForms` (`IsArchimedeanSlice` there), carried over to
the group-scheme setting.

- `IsArchimedeanSlice π φ e h`: for all `y` in a neighbourhood of `1` in `E` and every
  `x ∈ G(F∞)` with `π y = ofInfinite x`, `φ (e * y) = h x`. No local section of `π` is
  chosen. Since `π` is a covering map, near `1` the points `y` over `G(F∞)` correspond to
  the `x` near `1`, so `h` is determined near `1`, and its derivatives at `1` are the
  derivatives of `φ` at `e` along `G(F∞)`.
- `IsFiniteLevelSubgroup π L`: `L ≤ E` lies over `G(𝔸_f)` (`infinite (π y) = 1` for
  `y ∈ L`) and contains every `y` over `G(𝔸_f)` in some neighbourhood of `1`; i.e. `L` is an
  open subgroup of the preimage of `G(𝔸_f)`. For the identity covering these are the
  images of the open subgroups of `G(𝔸_f)`.
- `IsSmoothFunction π φ` (MW I.2.5): `φ` is continuous, has at every point a slice in
  `InfinitePlotSmoothFunctions F G` (the plot-smooth functions on `G(F∞)` used by the linear
  forms), and is right invariant under a finite-level subgroup.

## Automorphic functions

With `IsLeftInvariantUnder Γ φ` and `IsRightInvariantUnder L φ` for subgroups of `E`:

- `infiniteSubgroupPreimage π Kinf` is the full preimage in `E` of `Kinf ≤ G(F∞)`;
  `IsInfiniteSubgroupFinite π Kinf φ` says that the right translates of `φ` by this preimage
  span a finite-dimensional space.
- `IsCenterFinite hsmooth hcalc π φ`: one ideal `J` of finite codimension in the center of the
  complex enveloping algebra (`AdelicEnvelopingCenter F G hsmooth`) satisfies
  `(z h)(1) = 0` for every `z ∈ J`, every point `e` and every plot-smooth slice `h` of `φ`
  at `e`, with the action `plotSmoothCenterAction` of the linear forms. This is
  `zφ = 0` at every point. The condition is imposed on every slice at `e`, so it does not
  depend on a choice of slice.
- `HasModerateGrowth rho π φ`: `‖φ e‖ ≤ C ‖π e‖^r` with `C > 0`, for the adelic norm
  `RepresentationGrowth.adelicSourceNorm F G rho` (MW I.2.3 on the covering).
- `IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ Kinf rho φ`: left `Γ`-invariance,
  smoothness, finiteness under the preimage of `Kinf`, `𝔷`-finiteness and moderate growth.
  It has the same five conditions as the linear
  `Langlands.Automorphic.GroupSchemeFunctions.IsAutomorphicFunctionOn`, read on `E` through
  `π` (MW I.2.17).
- `IsGenuine π ε φ`: `φ (ζ e) = ε(ζ) φ(e)` for `ζ` in the kernel, for a character
  `ε : π.ker →* ℂˣ`. The genuine automorphic functions are the automorphic functions with
  this property. The statements about Eisenstein series apply to all automorphic functions
  on the covering, genuine ones included.

## Fréchet spaces of uniform moderate growth

- `HasUniformGrowthExponent hsmooth hcalc rho π R φ`: there is a family `h e` of plot-smooth
  slices of `φ`, one at each point `e`, such that for every `a` in the enveloping algebra
  `‖(a (h e))(1)‖ ≤ C_a ‖π e‖^R` for all `e`.
- `uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L`: the left `σ(G(F))`-invariant,
  continuous, right `L`-invariant functions on `E` of uniform growth exponent `R`, as a
  submodule of `E → ℂ`. The submodule proof adds and scales slice families. Plot-smoothness
  of the slices is part of the growth condition, and in the statements `L` is a finite-level
  subgroup, so the elements are smooth in the sense of `IsSmoothFunction`.
- `UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L` is this submodule as a type,
  for a closed matrix embedding `rho` with `N > 0`, as for the linear space of the same name.
  `UniformGrowthFrechetSpace.toFun` is the underlying function. `weightedDerivative a f` is
  the bounded function `e ↦ (a (h e))(1) ‖π e‖^{-R}`, computed on a slice family chosen
  from the growth condition (`sliceFamily`), and the topology is the coarsest topology that
  makes every `weightedDerivative a` continuous into `ℓ^∞(E)`. Differential operators are
  local, so `(a h)(1)` is the same for all slices `h` of `f` at `e`, and the seminorms
  `sup_e |(a f)(e)| ‖π e‖^{-R}` do not depend on the choice. The module does not prove this
  independence.

## Relation to the linear definitions

For the identity covering `π = MonoidHom.id (AdelicGroupPoints F G)` with
`σ = (rationalSubgroup F G).subtype`, the definitions express the same conditions as the
linear ones, but they are stated differently: the linear smoothness and `𝔷`-finiteness use
global slices `a ↦ φ(a, b)` at the finite points `b`, while here germs at every point are
used. Turning one form into the other needs left-translation invariance and locality of the
plot-smooth enveloping action, and this module proves neither.
