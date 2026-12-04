# Proportionality of local terms at an isolated fixed point

`curveEndomorphismGraphPointLocalTermProportional` proves
`CurveEndomorphismGraphPointLocalTermProportionalStatement` in universe `u`.
Fix a prime `ℓ`, an algebraically closed field `k` of prime characteristic
different from `ℓ`, a proper, smooth and integral curve `C` over `k` and a point
`x` of `C`. There is one endomorphism `c` of the unit of
`Dᵇc(Spec k)⟦ℚ̄_ℓ⟧` with the following property. Let `h` be an endomorphism of
`C` other than the identity, `F` a presentation of the fixed locus of the graph
correspondence of `h` with coefficients `ℚ̄_ℓ`, and `B` an open and closed part
of the fixed locus, proper over `k`, consisting of one point `b` lying over `x`.
Then the local term of the trace class on `B` is
`length 𝒪_{B,b} • c`. The factor `c` may depend on `ℓ`, `k`, `C` and `x`,
but not on `h`, `F`, `B` or `b`. The theorem does not determine `c`.

## Relation to SGA 5, Exposé III, (4.12.1)

The theorem is the normalization-insensitive `ℚ̄_ℓ` proportionality analogue
of SGA 5, Exposé III, (4.12.1), printed pp. 111–112. It is not that formula
itself, which differs in two respects.

- Coefficients. SGA 5, Exposé III, works with a commutative noetherian
  coefficient ring annihilated by an integer invertible on the base (III 1.1,
  printed p. 76), such as `ℤ/ℓⁿ`. The theorem works directly with the bounded
  constructible `ℚ̄_ℓ` categories and the trace class of weil-conjectures. It
  is not derived from the torsion formula.
- The factor. Formula (4.12.1) gives the local term at an isolated fixed point
  as the local intersection multiplicity times the pairing of the fibres of
  the coefficient maps at a geometric point over the fixed point. For the
  graph of `h` and the diagonal with constant coefficients and their canonical
  coefficient maps, this pairing is `1`. The theorem only asserts that a common
  factor `c` exists. That factor comes from the coincidence calculation in the
  `ℚ̄_ℓ` theory described below.

The multiplicity is the length of the local ring `𝒪_{B,b}`. The page
`CurveEndomorphismGraphPointLocalTerm.md`, which states the proposition,
explains why this length is the intersection multiplicity of the graph and the
diagonal at the fixed point, and which comparison of local terms a
derivation from the torsion formula would additionally require.

## Proof

The proof is the application of
`curveEndomorphismGraphPointLocalTermCoincidenceReduction` to two theorems:

- `graphSupportedClassSectionClass`, which identifies the supported class of
  the graph correspondence with the section class of the graph `(𝟙, h)` as a
  section of the first projection `C × C ⟶ C`;
- `sectionCoincidenceLocalTermProportional`, which gives, for the diagonal
  as the fixed section and a chosen identification of its dualizing pullback
  with the dualizing complex of `C`, a factor common to all moving sections at
  `x`.

The reduction takes this factor as `c`. The coincidence scheme of the graph
and the diagonal is the fixed locus of `h`, so the local term of the trace
class on `B` is the local term of the coincidence section on `B`.

## Literature

- SGA 5: A. Grothendieck et al., *Cohomologie ℓ-adique et fonctions L*,
  edited by L. Illusie, Lecture Notes in Mathematics 589, Springer (1977);
  Exposé III, 1.1 (printed p. 76) and 4.12 (printed pp. 111–112).
