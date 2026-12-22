# Properties of Arthur's measures for quasi-split unitary groups

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3, pp. 82–83: the invariant measures on
the quotients `N_{P'} ∩ N_P \ N_{P'}` defined by the Chevalley basis of the splitting and the
`ψ_F`-self-dual measure on `F`, which enter the unnormalized operators `J_{P'|P}`, their
products and their conjugation in (2.3.8)–(2.3.9) and Proposition 2.3.1. Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, arXiv:2410.13504v3, §1.2, p. 17, use the same measures for the
unitary groups `U_n`. The product formula behind the compatibility is that of
J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), §IV.1, p. 279:
`U' ∩ Ū = (U'' ∩ Ū) · (U' ∩ Ū'')` when the chamber distance is additive.

## Setting

All three statements concern the measures `μ Q Q' = unitaryArthurMeasure F E b n μF Q Q'`
(module `Langlands.Endoscopy.GenericIntertwining.UnitaryArthurMeasure`) for a quadratic
extension `E/F` of `p`-adic fields, compatible with the `ℚ_p`-algebra structures
(`IsScalarTower (Padic p) F E`, the hypothesis under which the Library proves that the
unitary group is closed in `GL_N(E)`), a family `b` (size `N = 2n` or `2n + 1`), a measure
`μF` in `SelfDualHaar` for an additive character `ψ`, a standard parabolic
`std c = QuasiSplitUnitary.standardParabolic F E b c` with Levi factor `M = (std c).M`, and
the set `S = parabolicsWithLevi std M` of parabolic decompositions with Levi factor `M` that
are conjugate to standard ones. The quotients `WeylQuotient Q.N Q'.N 1 = (N_Q ∩ N_{Q'}) \ N_{Q'}`
carry their Borel σ-algebras.

## The statements

- `UnitaryArthurMeasureBasicStatement`: for `Q, Q' ∈ S`, `μ Q Q'` is nonzero, finite on
  compact sets, and preserved by the right translations
  `QuotientIntegration.rightTranslate _ y` for `y ∈ N_{Q'}`. These are the hypotheses on
  the measures in `HasUnramifiedProducts` (module
  `Langlands.Endoscopy.GenericIntertwining.UnramifiedProducts`).
- `UnitaryArthurMeasureCompatibleStatement`: the family `μ` satisfies
  `LeviParabolic.MeasuresCompatibleOn S (chamberDistance std M) μ`: `μ Q Q` has total mass one
  for `Q ∈ S`, and for `Q, Q', Q'' ∈ S` with
  `chamberDistance Q Q'' = chamberDistance Q Q' + chamberDistance Q' Q''` the integral over
  `(N_Q ∩ N_{Q''}) \ N_{Q''}` of a continuous left `N_Q`-invariant function `φ ≥ 0` equals
  the iterated integral of `φ (x y)` over `x` in `(N_Q ∩ N_{Q'}) \ N_{Q'}` and then over `y` in
  `(N_{Q'} ∩ N_{Q''}) \ N_{Q''}`.
- `UnitaryArthurMeasureTransportStatement`: let `x : Lift (std c) (std d)` have the
  representative `x̃` whose matrix, read through `ClassicalTits.Unitary.frame F E b n`, is the
  type `A` Tits matrix `ClassicalTits.matrix .linear E a` of some `a : Signed N`, and let
  `Q, Q' ∈ S` and `R, R' : LeviParabolic (std d).M` satisfy `x.Transports Q R` and
  `x.Transports Q' R'` (`x̃ Q x̃⁻¹ = R`, `x̃ Q' x̃⁻¹ = R'`, together with the radicals). For
  every `Φ : (N_Q ∩ N_{Q'}) \ N_{Q'} → [0, ∞]` and `Φ' : (N_R ∩ N_{R'}) \ N_{R'} → [0, ∞]`
  with `Φ (y) = Φ' (x̃ y x̃⁻¹)` for `y ∈ N_{Q'}`, the integrals of `Φ` against `μ Q Q'` and of
  `Φ'` against `μ R R'` are equal; that is, conjugation by `x̃` carries `μ Q Q'` to `μ R R'`.

This file states the three properties and does not prove them.

## Why they hold

For `Q, Q' ∈ S` the radicals are products of root groups of the diagonal torus, and
`μ Q Q'` is the image of the Haar measure of `N_{Q'} ∩ N_{\bar Q}` given by the absolute
value of the top form of the Chevalley basis `{E_{kl}}` (see `UnitaryArthurMeasure.md`). The
quotient map restricts to a homeomorphism from `N_{Q'} ∩ N_{\bar Q}` onto
`(N_Q ∩ N_{Q'}) \ N_{Q'}`. Under it, the Haar measure goes to the right `N_{Q'}`-invariant
measure of the quotient (`N_{Q'}` and `N_Q ∩ N_{Q'}` are unimodular), which gives the basic
properties. Additivity of the chamber distance means that no root hyperplane separates `Q'`
from both `Q` and `Q''`. Hence
`N_{Q''} ∩ N_{\bar Q} = (N_{Q'} ∩ N_{\bar Q}) · (N_{Q''} ∩ N_{\bar Q'})` with unique
factorization, and the product of the two Haar measures is the Haar measure of the product
(Jacobian `1`); the factors are attached to the indices of the root vectors, so they
multiply in the same way. The matrix `ClassicalTits.matrix .linear E a` is a permutation
matrix with entries `±1`, so `Ad (x̃) E_{kl} = ± E_{π k, π l}` for a permutation `π`:
conjugation by `x̃`, an element of the unitary group, is an `F`-linear isomorphism from the
Lie algebra of `N_{Q'} ∩ N_{\bar Q}` onto that of `N_{R'} ∩ N_{\bar R}` that carries the top
form of the Chevalley basis to plus or minus the top form, and it therefore carries one
Haar measure to the other.

## Edge cases

- `Q = Q'`: the quotient is a point and `μ Q Q` is the Dirac mass there.
- `N ≤ 1` (`n = 0`): the unipotent radicals are trivial and every quotient is a point.
- Ramified `E/F` and `p = 2`: the factors `|2δ|_E^{1/4}` and `|δ|_E^{1/2}` can differ from
  `1`. The basic and compatibility statements hold for root vectors forming any `F`-basis of
  each root space and any finite positive factors. The transport statement uses that the
  root vectors and factors describe the same measure on every root space: the measure on
  the `2`-dimensional root spaces is the self-dual measure of `E` for `ψ ∘ Tr_{E/F}` in every
  case, and the measure on the antidiagonal lines is given by the coordinate in the
  Chevalley basis.
- None of the properties uses the self-duality of `μF`: they hold for every Haar measure on
  `F`. The self-duality fixes the normalization that the normalizing factors of (2.3.8)
  refer to.
