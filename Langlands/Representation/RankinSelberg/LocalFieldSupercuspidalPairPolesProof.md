# Proof: poles of supercuspidal Rankin–Selberg pairs over characteristic-zero local fields

The module `Langlands.Representation.RankinSelberg.LocalFieldSupercuspidalPairPolesProof`,
namespace `Langlands.RankinSelberg`, proves the proposition
`LocalFieldSupercuspidalPairPolesStatement.{u, uV, uW}` of the module
`Langlands.Representation.RankinSelberg.LocalFieldSelfPairPoleStatements` as the theorem
`localFieldSupercuspidalPairPoles`. Let `K` be a nonarchimedean local field of characteristic
zero with residue cardinality `q`, and let `τ`, `τ'` be irreducible, supercuspidal and
square-integrable representations of `GL_n(K)`, `n > 0`. If `L(s, τ × τ̌') = 1 / Q(q^{-s})`,
then `Q(q) ≠ 0`, `1` is a root of `Q` of multiplicity at most one, and `Q(1) = 0` exactly when
`τ ≅ τ'`.

The theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

Jacquet, Piatetski-Shapiro and Shalika, *Rankin–Selberg convolutions*, Amer. J. Math. 105
(1983), Proposition (8.1)(ii), printed p. 443, in the form with the contragredient used by the
Library's `SupercuspidalEqualRankLFactorStatement`. That form is proved in the Library by
`supercuspidalEqualRankLFactor` (module
`Langlands.Representation.RankinSelberg.SupercuspidalEqualRankLFactorProof`): for an irreducible
supercuspidal `π` and an irreducible `σ` of Whittaker type of `GL_(r+1)(F)`, `F` a p-adic field
with its canonical topology, the L-polynomial of `π × σ` is `∏_(a ∈ A) (1 − aX)` for the finite
set `A` of the numbers `a = q^{-u}` for which `π ⊗ |det|^{-u}` is equivalent to `σ̃`. The
derivation of the three conclusions from this product is the one in the Markdown of
`LocalFieldSelfPairPoleStatements`, section `LocalFieldSupercuspidalPairPolesStatement`.

## Contents

- `isUnitarizable_of_canonicalSquareIntegrable` (private): an irreducible representation of
  `GL_n(F)`, `F : PadicField p` with its canonical topology, that is square-integrable modulo
  the centre (`F.canonicalTopologicalData.IsSquareIntegrable`) is unitarizable. The proof
  chooses a Haar measure on the quotient of `GL_n(F)` by its centre and applies
  `HarishChandraSchwartz.isUnitarizable_of_isSquareIntegrable`, with the compact open subgroups
  cofinal by `GeneralLinear.compactOpen_cofinal`. It repeats the argument of the private lemma
  `isUnitarizable_of_squareIntegrable` of `Langlands.BaseChange.SupercuspidalNormTwistedPairPolynomial`.
- `padicSupercuspidalPairPoles F τ τ' hi hs hq hi' hs' hq' ψ ν Q hQ`: the statement for a p-adic
  field `F : PadicField p` with its canonical topology, rank `r + 1`, an additive Haar measure
  `ν`, and `hQ : IsPadicSymmetricLPolynomial F ψ ν τ (smoothContragredient τ') Q`. The
  conclusion is
  `Q.eval q ≠ 0 ∧ Q.rootMultiplicity 1 ≤ 1 ∧ (Q.IsRoot 1 ↔ Nonempty (τ.Equiv τ'))` with
  `q = F.canonicalTopologicalData.residueCardinality`. The proof:
  1. `σ = τ̌'` is irreducible (`GeneralLinear.supercuspidalContragredient`), supercuspidal
     (`GeneralLinear.isSupercuspidal_smoothContragredient`), square-integrable
     (`PadicField.TopologicalData.isSquareIntegrable_smoothContragredient`) and hence of
     Whittaker type for the standard character of `ψ`
     (`SupercuspidalLFactorCharacterization.isOfWhittakerType_of_isSupercuspidal`). Both `τ`
     and `σ` are unitarizable by the private lemma above.
  2. With a self-dual Haar measure `ν₀` of `ψ` (`HighlyRamified.nonempty_selfDualHaar`),
     `supercuspidalEqualRankLFactor` gives the finite set `A` and the L-polynomial
     `∏_(a ∈ A) (1 − aX)` for `ν₀`. The L-polynomial does not depend on the additive Haar
     measure (`IsPadicPairLPolynomial.unique_of_measure`), so `Q = ∏_(a ∈ A) (1 − aX)`.
  3. `Q(q) ≠ 0`: every `a ∈ A` has `‖a‖ = 1` (`IsContragredientTwistParameter.norm_eq_one`,
     for irreducible admissible unitarizable `τ` and `σ`), while `1 − aq = 0` would give
     `‖a‖ q = 1` with `q > 1`.
  4. `Q.rootMultiplicity 1 ≤ 1`: the multiplicity is `if 1 ∈ A then 1 else 0` by
     `lPolynomialPoleOrderAtZero_prod_one_sub_C_mul_X` (the pole order
     `lPolynomialPoleOrderAtZero` is `rootMultiplicity 1` by definition).
  5. `Q.IsRoot 1 ↔ Nonempty (τ.Equiv τ')`: `Q(1) = 0` exactly when `1 ∈ A`, and `1 ∈ A`
     exactly when `τ ≅ σ̃` (`one_mem_iff_of_supercuspidalTwistSet`). The canonical map
     `smoothBidual` from `τ'` to `σ̃ = (τ̌')~` is bijective for the admissible `τ'`
     (`smoothBidual_injective_of_compact_cofinal`,
     `smoothBidual_surjective_of_compact_cofinal`), so `τ ≅ σ̃` exactly when `τ ≅ τ'`.
- `topologicalDataSupercuspidalPairPoles` (private): the same conclusion for arbitrary
  topological data `T : F.TopologicalData`, rank `r + 1`, in the terms of the target statement:
  `JacquetLanglands.IsSquareIntegrable`, `AllField.RankinSelberg.IsPadicRankLPolynomial`, and
  the residue cardinality of `LocalFieldData.ofInstances F.Carrier`, all at the instances of
  `T`. The topological data of a p-adic field are unique
  (`PadicField.TopologicalData.eq_canonicalTopologicalData`), so `T` is the canonical one. At
  the canonical instances the three notions unfold definitionally to
  `F.canonicalTopologicalData.IsSquareIntegrable`, `IsPadicSymmetricLPolynomial F` (at
  successor ranks) and `F.canonicalTopologicalData.residueCardinality`, and
  `padicSupercuspidalPairPoles` applies.
- `localFieldSupercuspidalPairPoles : LocalFieldSupercuspidalPairPolesStatement.{u, uV, uW}`:
  write `n = r + 1`, and view `K` as the p-adic field `CharZeroLocalField.padicField K` over
  `ℚ_p`, `p` the residue characteristic, with the topological data
  `CharZeroLocalField.topologicalData K` (module `Langlands.LocalField.CharZeroPadicRealization`),
  which keep the carrier, field, topology and valuative relation of `K`; then apply
  `topologicalDataSupercuspidalPairPoles`.
