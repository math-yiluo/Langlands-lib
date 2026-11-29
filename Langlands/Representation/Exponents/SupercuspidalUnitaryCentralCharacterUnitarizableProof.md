# Unitarizability of supercuspidals with a unitary central character: proof

Module
`Langlands.Representation.Exponents.SupercuspidalUnitaryCentralCharacterUnitarizableProof`,
namespace `Langlands.Aubert.General.RepresentedParabolic`.

## Result

`supercuspidalUnitaryCentralCharacterUnitarizable` has type exactly
`SupercuspidalUnitaryCentralCharacterUnitarizableStatement.{u, v}`, the
proposition of the module
`Langlands.Representation.Exponents.MaximalLeviReducibilityUnitaryInputs`
([statement](MaximalLeviReducibilityUnitaryInputs.md), section I1). The field
universe `u` and the carrier universe `v` stay independent, and the theorem has
no hypotheses.

So, for every nonarchimedean local field `k : Type u` with Hausdorff topology,
every group scheme `H` over `Spec k` with `IsConnectedReductive H`, the
canonical point topology `RationalPointFamily.pointTopology` on
`rationalPoints H` with the assumed local compactness and
`NonarchimedeanGroup` structure, and every
`ρ : SmoothRep.{0, u, v} ℂ (rationalPoints H)` that is irreducible, whose
normalized Jacquet module `(jacquetFunctor p' l' r' hp' hr' hl' hmul').obj ρ`
is a subsingleton for every proper actual rational parabolic `p'` of `H` with
rational Levi `l'` and geometric unipotent radical `r'`, and that has a
`UnitaryCentralCharacter`, the representation `ρ.representation` is
unitarizable: it carries an invariant positive definite Hermitian form.

Lean reports only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Implemented proof

The proof introduces the binders of the statement in their order and installs
the same instances the statement installs.

1. `hH.isAffineHom` and Mathlib's `isAffine_of_isAffineHom` make the total
   scheme `H.X.left` affine. With the canonical point topology,
   `rationalPoint_t2Space k H` (module
   `Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups`) makes
   `rationalPoints H` Hausdorff. Local compactness and the nonarchimedean group
   structure are the statement's own instance binders.
2. The hypothesis `Nonempty (UnitaryCentralCharacter ρ.representation)` is
   destructed to a unitary character `c` of the full centre
   `Subgroup.center (rationalPoints H)` acting on `ρ` by scalars.
3. `supercuspidalUnitaryCoefficientCompactSupport` (module
   `Langlands.Representation.Exponents.SupercuspidalCoefficientCompactSupportProof`,
   [proof](SupercuspidalCoefficientCompactSupportProof.md)) proves
   `SupercuspidalUnitaryCoefficientCompactSupportStatement.{u, v}` with no
   hypotheses. Applied to `k`, `H`, `hH`, `ρ`, the irreducibility and
   Jacquet-vanishing hypotheses and `c`, it says that for every smooth-dual
   functional `ℓ` and every vector `v` the function `c.coefficientNorm ℓ.1 v`,
   the absolute value of the matrix coefficient descended to
   `rationalPoints H ⧸ Subgroup.center (rationalPoints H)`, has compact
   support. This is Renard VI.2.1, (a) implies (b).
4. `UnitaryCentralCharacter.isUnitarizable_of_compact_coefficientNorm_of_nonarchimedean`
   (module `Langlands.Representation.Unitary.CompactCoefficientProof`,
   [module page](../Unitary/CompactCoefficientProof.md)) takes a locally
   compact Hausdorff nonarchimedean group, a unitary central character `c`,
   smoothness (`ρ.isSmooth`), irreducibility and compact support of every
   coefficient norm modulo the full centre, and returns
   `IsUnitarizable ρ.representation`. It is applied to the data of steps 1–3.

Inside that published theorem the argument is Renard IV.3.2 for compactly
supported coefficients: compact open subgroups are cofinal by
`compactOpenSubgroupBasis`, irreducibility gives a nonzero smooth functional
`ℓ`, a continuous compactly supported coefficient norm is square integrable for
the inverse of the left Haar measure on the central quotient (a right Haar
measure), and `UnitaryCentralCharacter.coefficientProductForm` integrates the
products of coefficients of `ℓ` into an invariant positive definite Hermitian
form on the carrier of `ρ`.

## Prerequisites used

- `Langlands.Aubert.General.RepresentedParabolic.supercuspidalUnitaryCoefficientCompactSupport`,
  a proof without hypotheses (Renard VI.2.1, (a) implies (b), on the quotient
  by the full centre).
- `Langlands.UnitaryCentralCharacter.isUnitarizable_of_compact_coefficientNorm_of_nonarchimedean`,
  a proof whose hypotheses are all supplied above.
- `Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space` and
  Mathlib's `AlgebraicGeometry.isAffine_of_isAffineHom`, for the Hausdorff
  instance.

No unproved proposition enters the proof as a premise. The statement's
irreducibility, Jacquet-vanishing and unitary-central-character hypotheses are
used as stated; no admissibility, unimodularity or square-integrability input
is needed.

## Route and provenance

The statement is Renard, *Représentations des groupes réductifs p-adiques*
(French version dated 9 July 2026), registered as
`renard-2026-representations-groupes-reductifs-padiques`: VI.2.1, Théorème
(printed pp.137–139 / PDF pp.143–145), with VI.2.2 (PDF p.146) and IV.3.2,
Lemme (printed pp.99–100 / PDF pp.105–106). Renard deduces it by showing that
coefficients compactly supported modulo the centre are square integrable
modulo the centre, that irreducible supercuspidals are admissible (VI.2.2), and
that an admissible representation square integrable modulo the centre is
unitary (IV.3.2), the last step written for a unimodular group. The Library
route integrates against a right Haar measure on the quotient by the full
abstract centre instead: compact support gives square integrability directly,
so neither admissibility nor unimodularity is used, and definiteness comes from
irreducibility and a nonzero smooth functional.
