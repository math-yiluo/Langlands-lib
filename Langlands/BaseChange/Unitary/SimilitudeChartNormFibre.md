# Norm fibres in the multiplier charts of unitary similitude groups

The module `Langlands.BaseChange.Unitary.SimilitudeChartNormFibre` proves the clauses of
`ChartNormFibreComparison` (`SimilitudeChartGroup`) that concern a single regular chart point
`γ`. It then derives the whole comparison from the description of regular classes in each
factor, `UnramifiedSimilitudeRegularClassDescription` (`SimilitudeRegularClasses`).

Notation follows `SimilitudeChartGroup`. `D : SimilitudeChartDatum F n` is a finite family of
relative similitude data `D.relative i` over local fields `F i`. The ordinary and extension
point groups are `P₀`, `Pₑ`, with multipliers `ν₀ : P₀ → A₀ = ∏ (F i)ˣ` and
`νₑ : Pₑ → Aₑ = ∏ L_iˣ`. Their images are `B₀`, `Bₑ`. For a constraint `c` the chart
multipliers are `C₀ c`, `Cₑ c` (the common scalars, or `1`), and the chart groups are
`J₀ c = ν₀⁻¹(C₀ c)` and `Jₑ c = νₑ⁻¹(Cₑ c)`. `σ` denotes the cyclic action and
`coboundary b = σ(b)/b`. `Bₑσ c` is the group of multipliers in `Bₑ` whose coboundary lies in
`Qₑ c = Bₑ ⊓ Cₑ c`.

The mathematics is that of the passage between a unitary similitude group and its subgroup of
points with constrained multiplier. In this passage the stable conjugacy classes and norm
classes of the subgroup are counted through multiplier quotients. See Kottwitz, *Base change
for unit elements of Hecke algebras*, Compositio Math. 60 (1986), §4, and Clozel, *The
fundamental lemma for stable base change*, Duke Math. J. 61 (1990), §6.1(b)–(c). The Lean proofs
below are direct computations with the Library's definitions.

## Multiplier quotients

- `finite_quotient_of_le_sup_inf`: in commutative groups, let `f : A₀ →* A`, let `Y₀ ≤ A₀`
  have finite index, and let `S, R, den, B' ≤ A`. Suppose `f(Y₀) ≤ R`,
  `B' ≤ (f(A₀) ⊔ S) ⊓ R` and `f(Y₀) ⊔ (R ⊓ S) ≤ den`. Then `B' ⧸ den` (as
  `B' ⧸ den.subgroupOf B'`) is finite. The proof compares relative indices: `f(Y₀) ⊔ S` has
  finite index in `f(A₀) ⊔ S`, and its intersection with `B'` lies in `den`.
- `finiteIndex_range_sq_pi`: in a finite product of nonarchimedean local fields of
  characteristic zero, the squares have finite index in the units. This is the factorwise
  statement `GaloisCohomology.Local.finiteIndex_range_powMonoidHom`.

## Scalar similitudes

- `scalarSimilitude σ s`: for an algebra involution `σ` over `R` and `s : Rˣ`, the scalar `s` as
  a similitude with multiplier `s²`. `multiplier_scalarSimilitude` and
  `underlyingUnit_scalarSimilitude` give its multiplier and its unit.
  `commute_scalarSimilitude` states that it is central.
- `SimilitudeChartDatum.scalar₀ t` and `scalarₑ t` (for `t : A₀`) are the componentwise scalar
  similitudes of the ordinary groups and of the extension groups (at the base-changed scalars).
  Their multipliers are `t²` (`ν₀_scalar₀`) and the base change of `t²` (`νₑ_scalarₑ`).
  `scalar₀_mem_twistedCentralizer` and `scalarₑ_mem_twistedCentralizer` show that they lie in
  every ordinary centralizer and every twisted centralizer. The second uses
  `UnramifiedSimilitudeDatum.action_scalarSimilitude`: an upper scalar similitude at a base
  scalar is fixed by the cyclic action.
- Hence the squares `squares₀` of `A₀` map into the multipliers of every centralizer:
  `squares₀_le_map_twistedCentralizer` and `squares₀_le_map_twistedCentralizerₑ`.

## Norms and twisted conjugation

- `SimilitudeModel.isStablyConjugate_conj`: stable conjugacy is preserved by conjugation in
  the similitude group.
- `UnramifiedSimilitudeDatum.scalarNorm_generator`: the scalar norm is invariant under the
  cyclic generator.
- `UnramifiedSimilitudeDatum.isNormOf_twistedConj`: if `δ` is a norm of `γ`, so is
  `g⁻¹ δ σ(g)`. The multiplier condition holds because the scalar norm kills coboundaries. The
  conjugacy condition holds because the ordered norm of `g⁻¹ δ σ(g)` is `g⁻¹ N(δ) g`, using
  `σ^d = 1`.
- `UnramifiedSimilitudeDatum.exists_unitsMap_eq_of_fixed`: a unit of the cyclic algebra fixed
  by the generator comes from the base field.

## Chart fibres

The following hold for `D : SimilitudeChartDatum F n` and a constraint `c`.

- `ν₀_eq_scalarNorm`: for `δ` in the ambient norm fibre of `γ`, `ν₀ γ = N(νₑ δ)`.
- `twistedConj_mem_ambientNormFibre`: the ambient norm fibre is stable under twisted
  conjugation.
- `exists_twistedConj_multiplier_eq`: if `δ` is in the ambient norm fibre of `γ` and `b ∈ Bₑ`
  has `N(b) = ν₀ γ`, then some twisted conjugate of `δ` has multiplier `b`. Indeed
  `b / νₑ δ` lies in `Bₑ ⊓ ker N`, which equals `coboundary(Bₑ)` (`Bₑ_inf_ker_scalarNorm`,
  Hilbert's Theorem 90 for multipliers, `SimilitudeChartMultiplierNorms`).
- `normFibre_nonempty_iff`: the chart norm fibre of `γ` is nonempty if and only if
  `ScalarNormCondition c γ` holds and the ambient norm fibre is nonempty.
- `twistedCentralizer_J₀` and `twistedCentralizer_Jₑ`: the chart centralizers are the
  intersections of the ambient centralizers with the chart groups.

### Indexing of chart classes

- `chartClassIndexing₀` (for finite `I`): `ChartClassIndexing ν₀ (C₀ c) B₀ id x` holds for
  every `x : J₀ c`. The finiteness of the multiplier quotient comes from
  `finite_quotient_of_le_sup_inf` with `Y₀` the squares, since scalar similitudes give squares
  in the centralizer multipliers.
- `scalarAction_mem_Qₑ`, `Qₑ_le_Bₑσ` and `map_twistedCentralizer_le_Bₑσ`: `Bₑσ c` contains the
  chart multipliers and the multipliers of the twisted centralizer.
- `mem_range_extendScalars_of_fixed`: multipliers fixed by `σ` are base-changed multipliers.
- `Bₑσ_le` (for nonempty `I`): `Bₑσ c ≤ (extendScalars(A₀) ⊔ Cₑ c) ⊓ Bₑ`. For `c = one`,
  elements of `Bₑσ c` are fixed by `σ`. For `c = common`, the coboundary of `b ∈ Bₑσ c` is a
  common scalar `s` of norm one. Hilbert's Theorem 90 for the common cyclic algebra
  (`IsCyclicAlgebra.exists_unit_div_sigma_eq_of_algebraNorm_eq_one`) writes `s = y / σ(y)`.
  Then `b · y` is fixed by `σ`.
- `chartClassIndexingₑ` (for finite nonempty `I`):
  `ChartClassIndexing νₑ (Cₑ c) (Bₑσ c) σ δ` holds for every `δ : Jₑ c`.

### Representatives and the comparison

- `nonempty_conjugacyRepresentatives_ordinaryFibre`: class representatives of the stable class
  of `γ i` in each factor give class representatives of the ordinary chart fibre.
- `nonempty_conjugacyRepresentatives_normFibre`: twisted class representatives of the norm fibre
  of `γ i` in each factor give twisted class representatives of the chart norm fibre.
- `chartNormFibreComparison_of_representatives`: `ChartNormFibreComparison D c` holds if, for
  every regular chart point `γ` and every factor `i`, the stable class of `γ i` and the norm
  fibre of `γ i` have class representatives.
- `chartNormFibreComparison_of_classDescription`: `ChartNormFibreComparison D c` holds if
  `UnramifiedSimilitudeRegularClassDescription (D.relative i)` holds for every `i`. Only the
  last two conjuncts of that description, the two families of representatives, are used.
