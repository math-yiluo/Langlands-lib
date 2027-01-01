# Partial normalizing factors for quasi-split even special orthogonal groups

`Langlands.Global.EvenOrthogonalGroupScheme.EvenOrthogonalPartialNormalizationStatement`
states the meromorphic continuation of the two finite Euler products away
from a distinguished finite place `u`. The source is J. Arthur, *The endoscopic
classification of representations: orthogonal and symplectic groups* (2013),
§2.3, p. 85 following (2.3.14) and p. 86 in the proof of (2.3.16). This is
the partial product step of the argument. The statement gives neither the
completed functional equation nor a comparison of local operators at `u`.

## Global data

Over a number field `K`, take `G = evenSO K m d` of dimension `2m+2` in its
standard representation, with `d : Kˣ`. Take cuts `c` of `m` and chamber weights
`e, e'` for the same cuts. The associated parabolics `P, P'` have common
Levi `M = standardLevi K m d True c` with blocks `GL_{c.width k}` and residual
group `G₋ = evenSO K (m - c.last) d`. Each parabolic has a root presentation
with the indicated split tori, monomorphisms and finite relative Weyl group.
These presentations define the two regular regions. The statement includes
the affine structure map assumption on `G`.

`IsSphericalLeviDatum` uses the following hypotheses.

* `Pi k` is an irreducible cuspidal summand for each block, in the space of
  `D (c.width k)`. At each finite `v ≠ u` its spherical Hecke eigencharacter
  for the integral compact and the upper triangular Borel is
  `generalLinearSatakeCharacter v (s v k)`.
* The residual split central torus data have injective character restriction
  of finite-index image and right-invariant norm-one Haar measure. The
  subspace `Pm` in the positive-central rational quotient `L²` is closed,
  nonzero, stable under right translation and topologically irreducible.
  At `v ≠ u` its spherical Hecke eigencharacter for `Kf v` and
  `placeMinimalParabolic` is given by `tm v 0` as specified below.
* For each `v ≠ u` and every complex character parameter `λ` of `P`,
  `tm v λ` is spherical in the chosen local coordinates. Its character on
  the entire residual minimal parabolic is the one at zero times the value
  of `parameterCharacter` for `λ` on the residual element placed at `v` and
  embedded by `chamberLeviPoint he`. This keeps the twist on a globally
  split residual `SO₂`. It is trivial on a semisimple residual group or
  an anisotropic binary torus, even at places where the latter splits.

The statement also requires special maximal compact subgroups `Kf v` for
`v ≠ u`, agreeing with the integral subgroup cofinitely, and
`IsGenericGlobalParameter` for `Pm` with cuspidal constituents `Pc j` of
sizes `Nc j`. This is the standard lift input on the residual group. The
statement places no condition of supercuspidality at `u`.

## Coordinates at the finite places

`SphericalPlaceData d v` contains a `FinitePlaceData` chart, a uniformizer
of order one in `K_v`, the discriminant character `eta`, a splitting field
in the sense of a characteristic-zero extension containing a square root
`ρ` of the local discriminant `dv`, and an optional square root `z` in the
local field itself. A supplied `z` maps to `ρ`. The factor conventions `C`
use the chart character via `IsBaseCharacter`. Away from `u`, the chart
characters are components of the standard global character scaled by a
single `b ∈ Kˣ`. The chart also supplies a self-dual Haar measure.

In the split case `IsSphericalDatum` forces `z = some r`. The chart sends
`dv a²` to `d`, so `residualSatakeCharacter` uses `splitSatakeCharacter`
with root `eF (r a)` in `K_v`. In the nonsplit case it uses
`outerSatakeCharacter`, and the unused last coordinate of `tm` must be one.
These characters include the residual half modulus. The split character
uses the eigenvalue on the selected isotropic line of the binary plane.

`twistedSatakeParameter he (B v) λ (s v) (tm v λ)` reads the first `m+1`
rows via the cell coordinates of `c.widen`. In cell `(k,j)` the value is
`s v k j` times the parameter character on the adelic Levi image of
`blockCoweightPoint` for that uniformizer, block and row. The remaining
rows read `tm v λ`, including the binary coordinate. The default value one
for a dual cell or an out-of-range middle index is unused on these rows.

`IsSphericalBlockPair` requires weight spaces with the traces specified by
`IsSphericalLeviParameter` on the whole Weil group times `SL₂`, and
`ArthurNormalization.BlockPairs` for the even Levi of the flag without a
wing. In particular the nonsplit plane contributes `1` and `eta`, including
when `eta` is ramified. The pairs have continuous finite representations.

## Order and continuation

Let `a_v(λ)` denote `sphericalEulerFactor (B v) he he' wt (pair v λ) (cont v λ)`.
The local labels are `-e` and `-e'`. The raw `chamberNormalizingFactor`
receives the target label first and the source label second. Indeed the
parameter uses geometric Frobenius and `artinFactorPair` dualizes the
geometric pair. Opposite weights in the dual Lie algebra are paired by
an invariant form. Selecting the opposite weights compensates for this
dualization, including for the quadratic character, which is self-dual.
The twist is in the pairs, so the final extra parameter is zero and the
block exponent vanishes for any `wt`. Write `a'_v` for the same definition
with `he` and `he'` exchanged, using the **same** pairs.

There exist functions `f,f'` on `X*(P) ⊗ ℂ`, each meromorphic in linear
coordinates with its own open dense domain of holomorphy and local
denominators, and a real threshold `R` such that

* `HasProd (v ↦ a_v(λ)) (f λ)` for `λ` regular above `R` for `P`, and
* `HasProd (v ↦ a'_v(λ)) (f' λ)` when the transport of `λ` by `weylParameter`
  through `M` is regular above `R` for `P'`.

Both products run over finite `v ≠ u`. Each equality is required in its own
region. With no moving roots the products are empty at each place and the
constant function one suffices.

## Derivation from the global factors

At almost all places the character has conductor zero, the discriminant
character is unramified and the residual compact is integral. The spherical
Hecke eigencharacter determines the Satake orbit. In particular the residual
standard eigenvalue multiset at zero agrees with that in the generic global
parameter, independently of the choice of representatives. For the unramified
nonsplit plane its last two entries are `1,-1`. Arthur's maximal-Levi calculation
on p. 86 applies to the separating roots by taking the paired blocks of
(2.3.4). In determinant coordinates the terms are as follows.

* Between blocks the roots give Rankin–Selberg factors for `Pi k` with the
  dual of `Pi l` at `λ_k - λ_l`, or with `Pi l` at `λ_k + λ_l`.
* Inside a block the even orthogonal dual group gives the exterior square
  at `2λ_k`. A block of size one contributes no such roots.
* With trivial residual twist the mixed factors use `Pi k` against the
  `Pc j` at `λ_k`, by the residual multiset identity. For a globally split
  binary residual group the irreducible residual summand is a single
  automorphic character. Use that character and its inverse, with the two
  corresponding shifts `λ_k ± λ₋`. Exchanging isotropic lines exchanges these
  two terms together with their shifts.

Opposite roots dualize the representations and reverse the signs of the
linear forms. Regularity makes the real parts of the selected forms large
in the corresponding chamber. The partial products of the ratios
`L(s)/L(1+s)` then converge by the cuspidal Satake bounds. Meromorphic
continuation follows from Rankin–Selberg theory and the exterior square
continuation used by Arthur. Finitely many exceptional local factors are
ratios in exponentials of linear forms times nonzero exponential factors
from the epsilon terms. They preserve meromorphicity, and the threshold
can be increased to avoid their poles in the convergence region. This
argument retains dyadic places and ramified discriminants. It uses no
classification of the ambient group.
