# Properties of Arthur's measures for `Sp_{2n}` and `SO_{2n+1}`

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, AMS Colloquium Publications 61 (2013), §2.3, pp. 82–83: the invariant measures on
the quotients `N_{P'} ∩ N_P \ N_{P'}` defined by the Chevalley basis of the splitting and the
`ψ_F`-self-dual measure on `F`, which enter the unnormalized operators `J_{P'|P}`, their
products and their conjugation in (2.3.8)–(2.3.9) and Proposition 2.3.1. The same measures
are those of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, §1.2, p. 17.
The product formula behind the compatibility is that of J.-L. Waldspurger, *La formule de
Plancherel pour les groupes p-adiques, d'après Harish-Chandra*, J. Inst. Math. Jussieu 2
(2003), §IV.1, p. 279: `U' ∩ Ū = (U'' ∩ Ū) · (U' ∩ Ū'')` when the chamber distance is
additive.

## Setting

All three statements concern the measures `μ Q Q' = splitBCArthurMeasure F b n μF Q Q'`
(module `Langlands.Endoscopy.GenericIntertwining.SplitBCArthurMeasure`) for a `p`-adic field
`F`, a family `b` (`Sp_{2n}` or `SO_{2n+1}`), a measure `μF` in `SelfDualHaar` for an additive
character `ψ`, a standard parabolic `std c = SplitBC.standardParabolic F c` with Levi factor
`M = (std c).M`, and the set `S = parabolicsWithLevi std M` of parabolic decompositions with
Levi factor `M` that are conjugate to standard ones. The quotients
`WeylQuotient Q.N Q'.N 1 = (N_Q ∩ N_{Q'}) \ N_{Q'}` carry their Borel σ-algebras.

## The statements

- `SplitBCArthurMeasureBasicStatement`: for `Q, Q' ∈ S`, `μ Q Q'` is nonzero, finite on
  compact sets, and preserved by the right translations
  `QuotientIntegration.rightTranslate _ y` for `y ∈ N_{Q'}`. These are the hypotheses on
  the measures in `HasUnramifiedProducts` (module
  `Langlands.Endoscopy.GenericIntertwining.UnramifiedProducts`).
- `SplitBCArthurMeasureCompatibleStatement`: the family `μ` satisfies
  `LeviParabolic.MeasuresCompatibleOn S (chamberDistance std M) μ`: `μ Q Q` has total mass one
  for `Q ∈ S`, and for `Q, Q', Q'' ∈ S` with
  `chamberDistance Q Q'' = chamberDistance Q Q' + chamberDistance Q' Q''` the integral over
  `(N_Q ∩ N_{Q''}) \ N_{Q''}` of a continuous left `N_Q`-invariant function `φ ≥ 0` equals
  the iterated integral of `φ (x y)` over `x` in `(N_Q ∩ N_{Q'}) \ N_{Q'}` and then over `y` in
  `(N_{Q'} ∩ N_{Q''}) \ N_{Q''}`.
- `SplitBCArthurMeasureTransportStatement`: let `x : Lift (std c) (std d)` have the
  representative `x̃` with matrix `ClassicalTits.matrix (BC.kind b) F a` for a signed
  permutation `a` (read through `ClassicalTits.BC.frame`), and let `Q, Q' ∈ S` and
  `R, R' : LeviParabolic (std d).M` satisfy `x.Transports Q R` and `x.Transports Q' R'`
  (`x̃ Q x̃⁻¹ = R`, `x̃ Q' x̃⁻¹ = R'`, together with the radicals). For every
  `Φ : (N_Q ∩ N_{Q'}) \ N_{Q'} → [0, ∞]` and `Φ' : (N_R ∩ N_{R'}) \ N_{R'} → [0, ∞]` with
  `Φ (y) = Φ' (x̃ y x̃⁻¹)` for `y ∈ N_{Q'}`, the integrals of `Φ` against `μ Q Q'` and of `Φ'`
  against `μ R R'` are equal; that is, conjugation by `x̃` carries `μ Q Q'` to `μ R R'`.

This file states the three properties and does not prove them.

## Why they hold

For `Q, Q' ∈ S` the radicals are products of root groups of the diagonal torus, and
`μ Q Q'` is the image of the Haar measure of `N_{Q'} ∩ N_{\bar Q}` normalized by the root
vectors `X_α` (see `SplitBCArthurMeasure.md`). The quotient map restricts to a homeomorphism
from `N_{Q'} ∩ N_{\bar Q}` onto `(N_Q ∩ N_{Q'}) \ N_{Q'}`. Under it, the Haar measure goes to
the right `N_{Q'}`-invariant measure of the quotient (`N_{Q'}` and `N_Q ∩ N_{Q'}` are
unimodular), which gives the basic properties. Additivity of the chamber distance means
that no root hyperplane separates `Q'` from both `Q` and `Q''`. Hence
`N_{Q''} ∩ N_{\bar Q} = (N_{Q'} ∩ N_{\bar Q}) · (N_{Q''} ∩ N_{\bar Q'})` with unique factorization,
and the product of the two root-vector Haar measures is the root-vector Haar measure of the
product (Jacobian `1`). Conjugation by a Tits matrix permutes the root vectors up to sign:
`Ad (x̃) X_α = ± X_{wα}`, because `ClassicalTits.matrix` is a product of the pinned simple
reflections `ClassicalTits.Simple.pinned` of the same splitting (`PinnedMatrixStatement`,
proved as `ClassicalTits.pinnedMatrix`) and `{± X_α}` is a Chevalley basis. It therefore carries
the root-vector Haar measure of `N_{Q'} ∩ N_{\bar Q}` to that of `N_{R'} ∩ N_{\bar R}`.

## Edge cases

- `Q = Q'`: the quotient is a point and `μ Q Q` is the Dirac mass there.
- `p = 2`: the factors `1/2` and `2` in the root vectors of `SO_{2n+1}` (and `1/2` on the
  antidiagonal of `Sp_{2n}`) are those of the Chevalley basis. The basic and compatibility
  statements hold for any choice of nonzero root vectors. The transport statement needs these
  factors: with another factor on one root, conjugation by a Tits matrix can multiply the
  measure by a power of `|2|`.
- None of the properties uses the self-duality of `μF`: they hold for every Haar measure on
  `F`. The self-duality fixes the normalization that the normalizing factors of (2.3.8)
  refer to.
- For `n = 0` the group is trivial and every quotient is a point.
