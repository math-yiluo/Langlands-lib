# Properties of Arthur's measures for the quasi-split full orthogonal group `O_{2m+2}`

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

All three statements concern the measures `μ Q Q' = fullOrthogonalArthurMeasure F m d μF Q Q'`
(module `Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurMeasure`, the same root
vectors and factors as for `SO_{2m+2}`) for a `p`-adic
field `F`, `d ∈ F^×`, a measure `μF` in `SelfDualHaar` for an additive character `ψ`, a proof
`hf` of `ClassicalTits.Even.FullParabolicStatement` (the parabolic decompositions of the full
orthogonal group `ClassicalTits.Even.fullPoints m d`), a standard parabolic
`std s = ClassicalTits.Even.fullParabolic hf F s` of a standard flag `s` with Levi factor
`M = (std s).M`, and the set `S = parabolicsWithLevi std M` of parabolic decompositions with
Levi factor `M` that are conjugate to standard ones. Every statement takes `hf` as a
hypothesis. The quotients `WeylQuotient Q.N Q'.N 1 = (N_Q ∩ N_{Q'}) \ N_{Q'}`
carry their Borel σ-algebras.

## The statements

- `FullOrthogonalArthurMeasureBasicStatement`: for `Q, Q' ∈ S`, `μ Q Q'` is nonzero, finite
  on compact sets, and preserved by the right translations
  `QuotientIntegration.rightTranslate _ y` for `y ∈ N_{Q'}`. These are the hypotheses on the
  measures in `HasUnramifiedProducts` (module
  `Langlands.Endoscopy.GenericIntertwining.UnramifiedProducts`).
- `FullOrthogonalArthurMeasureCompatibleStatement`: the family `μ` satisfies
  `LeviParabolic.MeasuresCompatibleOn S (chamberDistance std M) μ`: `μ Q Q` has total mass one
  for `Q ∈ S`, and for `Q, Q', Q'' ∈ S` with
  `chamberDistance Q Q'' = chamberDistance Q Q' + chamberDistance Q' Q''` the integral over
  `(N_Q ∩ N_{Q''}) \ N_{Q''}` of a continuous left `N_Q`-invariant function `φ ≥ 0` equals
  the iterated integral of `φ (x y)` over `x` in `(N_Q ∩ N_{Q'}) \ N_{Q'}` and then over `y` in
  `(N_{Q'} ∩ N_{Q''}) \ N_{Q''}`.
- `FullOrthogonalArthurMeasureTransportStatement`: let `K` be a field of characteristic zero
  over `F` with a square root `r` of `d`, let `x : Lift (std s) (std t)` have a representative
  `x̃` that, read in the split coordinates `ClassicalTits.Even.fullFrame m d r hr` over `K`, is the
  Tits matrix `ClassicalTits.matrix .even K a` of a signed permutation `a`, and let `Q, Q' ∈ S`
  and `R, R' : LeviParabolic (std t).M` satisfy `x.Transports Q R` and `x.Transports Q' R'`.
  For every `Φ : (N_Q ∩ N_{Q'}) \ N_{Q'} → [0, ∞]` and `Φ' : (N_R ∩ N_{R'}) \ N_{R'} → [0, ∞]`
  with `Φ (y) = Φ' (x̃ y x̃⁻¹)` for `y ∈ N_{Q'}`, the integrals of `Φ` against `μ Q Q'` and of
  `Φ'` against `μ R R'` are equal; that is, conjugation by `x̃` carries `μ Q Q'` to `μ R R'`.

This file states the three properties and does not prove them.

## Why they hold

For `Q, Q' ∈ S` the radicals are products of the root groups of the root vectors of the
definition (the `F`-rational root spaces of the maximal split torus in `M`, which are lines
or, for the roots `± e_i` when `d` is not a square, planes). The measure `μ Q Q'` is the image
of the Haar measure of `N_{Q'} ∩ N_{\bar Q}` that the absolute value of the top form of the
Chevalley basis and `μF` define (see `EvenOrthogonalArthurMeasure.md`). The quotient map
restricts to a homeomorphism from `N_{Q'} ∩ N_{\bar Q}` onto `(N_Q ∩ N_{Q'}) \ N_{Q'}`, and
the Haar measure goes to the right `N_{Q'}`-invariant measure of the quotient, which gives
the basic properties. Additivity of the chamber distance gives
`N_{Q''} ∩ N_{\bar Q} = (N_{Q'} ∩ N_{\bar Q}) · (N_{Q''} ∩ N_{\bar Q'})` with unique
factorization, and the measures multiply because each root space carries its own factor.
A Tits matrix in the split coordinates is a product of the pinned simple reflections
`ClassicalTits.Simple.pinned` of the kind `.even` and possibly the exchange of the two
middle coordinates (`ClassicalTits.componentMatrix`); both permute the Chevalley basis
`{skew_S (E_q)}` of the split coordinates up to sign. Conjugation by `x̃` therefore preserves
the absolute value of the top form, and carries the measure of `N_{Q'} ∩ N_{\bar Q}` to that
of `N_{R'} ∩ N_{\bar R}`, whatever the rational coordinates in which the two measures are
written.

## Edge cases

- `Q = Q'`: the quotient is a point and `μ Q Q` is the Dirac mass there.
- `d` a square: both kinds of standard flags occur (with and without wing), and the root
  vectors are those of the split coordinates of the chosen root, for both kinds.
- `d` not a square: only flags without wing exist, and the plane root spaces carry the
  factors `|4d|^{∓1/2}`. These factors matter for the transport statement, since a Weyl
  element can exchange the roots `e_i` and `-e_j`; the basic and compatibility statements
  hold for any positive finite factors.
- None of the properties uses the self-duality of `μF`: they hold for every Haar measure on
  `F`. The self-duality fixes the normalization that the normalizing factors of (2.3.8)
  refer to.
- An odd number of sign changes in `a` gives an element of determinant `-1`; its Tits
  matrix contains the exchange `ClassicalTits.componentMatrix` of the two middle split
  coordinates, which also permutes the Chevalley basis up to sign.
- For `m = 0` the group is `O_2` of the binary plane, there are no roots, and every quotient
  is a point.
