# Test vectors for the regular-point weak expansion from dual-identity data

The module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularTestVectorData`
states `WeakExpansionRegularTestVectorDataOnStatement` and proves
`weakExpansionRegularTestVectorOn_of_data`. The theorem shows that this statement implies
`WeakExpansionRegularTestVectorOnStatement` (module `RationalWeakExpansionRegularTestVectors`)
for the same predicate `Q`. It turns the search for a test vector into the search for a
covariant map with a dual identity, in the form of the predicate `AverageTestDualIdentity` of
`Langlands.Representation.Jacquet.StandardAverageTestFunctional`. The file states
`WeakExpansionRegularTestVectorDataOnStatement` and does not prove it; the reduction theorem is
proved. The module `RationalWeakExpansionRegularConstantsCFactorRegularProof` proves the
statement for the predicate `cFactorRegularTwists`
(`weakExpansionRegularTestVectorDataOn_cFactorRegularTwists`).

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333, registered as
`waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`. Formulas (3) and (4) in the
proof of Proposition V.1.1 are on printed pp. 290–292 (one-based PDF pp. 56–58). The statement
packages the normalization computed there through a covariant map and a compact-average
test functional.

## Setting and notation

The setting and notation are those of `WeakExpansionRegularTestVectorOnStatement` and of
`WeakExpansionRegularConstantsStatement`. In particular `ρ` is the normalized induced
representation `induced χ` of `G(F)`, `M'(F)` is `standardLeviPoints i ν (rootSet i ν I')`,
`𝐋 = lowerAmbient i ν (rootSet i ν I')` is the Levi subgroup scheme with rational points
identified with `M'(F)` by `leviRationalPointHomeomorph i ν I'`, and

`L_s(v ⊗ ℓ)(m) = lowerCompactCoefficient … (PM s) χ ((C s).value ((compactTensor χ).symm (v ⊗ ℓ))) m`

for `v` in the induced representation, a smooth linear form `ℓ` on it and
`m ∈ 𝐋(F)`. `Q : unitaryUnramifiedCharacters νM → Prop` is a predicate on the unitary
unramified characters of `M(F)`.

## `WeakExpansionRegularTestVectorDataOnStatement`

Assume the premises of `WeakExpansionRegularConstantsStatement`: `π` square integrable modulo
`C_M` for `mu`, some simple root outside `I'`, `K` a special vertex compact, the Weyl
representatives lifted in `K`, and the common source normalization of the packages `PM s`.
Fix a regular unitary twist `χ` with `Q χ`, regular extensions `C s` of `c_{P'|P}(s, ·)` at
`χ`, a compact-open normal basis `B` whose members satisfy
`StandardParabolicBasisMember i ν (rootSet i ν I') qA` (`hmem`), and admissibility of the induced
representation. Then for every Weyl index `s`,

`AverageTestDualIdentity hB hA (induced χ).representation (induced χ).isSmooth φ L_s`

with `φ = leviRationalPointHomeomorph i ν I'`. Spelled out: there are an admissible smooth
representation `σ` of `M'(F)` on which `A(F)` (the split component `hA`) acts through a
unitary character, and a linear map `E` from the induced representation to `σ` with

- `E(ρ(m u) x) = δ^{1/2}(m) σ(m) E(x)` for `m ∈ M'(F)`, `u ∈ U'(F)` and every `x`, where
  `δ^{1/2}` is `standardHalfModulus i ν (rootSet i ν I')`;
- `L_s(v ⊗ ℓ)(m) = 0` for all `ℓ` and `m` whenever `E(v) = 0`;
- there is a set `S` of smooth linear forms on `σ` that separates the vectors of `σ` up to
  translation (for every `y ≠ 0` there are `w ∈ S` and `m ∈ M'(F)` with `w(σ(m) y) ≠ 0`) such
  that for every `w ∈ S` there is `K₁ ∈ B` such that `K₁ ∩ M'(F)` fixes `w`
  and lies in the kernel of `δ^{1/2}`, and `L_s(v ⊗ ℓ_w)(m) = w(σ(φ m) E(v))` for all `v` and
  `m ∈ 𝐋(F)`, where `ℓ_w = averageTestFunctional hB ρ hρ σ E w hK₁` is the linear form
  `x ↦ w(E(e_{K₁} x))`, `e_{K₁}` being the average over `K₁`.

Unlike `WeakExpansionRegularTestVectorOnStatement`, this statement involves no Casselman pairing
and no weak constant term: it is a property of the lower coefficients `L_s` alone.

## `weakExpansionRegularTestVectorOn_of_data`

For every predicate `Q`, `WeakExpansionRegularTestVectorDataOnStatement … Q` implies
`WeakExpansionRegularTestVectorOnStatement … Q`.

**Proof.** Introduce the premises of the conclusion: the stable Casselman pairing `b` of
`D = standardCasselmanPairingData hG hi hν hζ' hB hA hmem`, the index `s` and the
nonvanishing hypothesis on `L_s`. The two normalized Jacquet actions of `D` are admissible
(`standardCasselmanPairingData_normalizedActions_isAdmissible`), and the image of `A(F)` is
central in `M'(F)` (`standardComponentHom_commute`). The theorem
`exists_averageTestFunctional_of_averageTestDualIdentity`, applied with `X = 𝐋(F)`, the map
`φ`, the point `x₀ = φ^{-1}(1)` and the data of the hypothesis at `s`, gives a smooth linear
form `ℓ` whose unitary coefficient tensor constant term at `φ m` equals `L_s(v ⊗ ℓ)(m)` for
all `v` and `m`, with `L_s(v ⊗ ℓ)(m) ≠ 0` for some `v` and `m`. The weak value
`weakCasselmanTensorValue … b m (v ⊗ ℓ)` is by definition the coordinate at `φ m` of
`StablePairingData.unitaryCoefficientTensorConstantTerm`, so this is the conclusion.

## Relation to the component maps and the normalization

The map `E` in the factor-regular construction is `regularForwardJacquetMap ∘ Jacquet.mk`,
the normalized Jacquet projection along `U'` followed by the forward component at `s`.
In Waldspurger's nested case of (4), with `s = 1` and `P ⊂ P'`, this is evaluation at the
identity in the induced-in-stages model `Ind_{P'}^G π'`, where `π' = Ind_{M' ∩ P}^{M'} ω`.
On printed p. 292 the source takes a dual section supported in `P'(Ū' ∩ K)` and computes
its opposite component using `J_{P̄'|P'}`.

The factor-regular construction chooses a lower test section that defines the smooth
functional `w` by compact-picture duality. Its compact-average test functional on the
upper representation is `ℓ_Q = w ∘ E ∘ e_Q`. On the common convergence domain, the two
pairings in `RationalWeakExpansionAuxiliaryPositivePairing` use the upper and lower test
support masses `μ` and `μ'`, related by `μ = γ⁻¹ q μ'`. Here `q` is the mass of the
test orbit in the radical quotient and `γ` is the source gamma. The first pairing
identifies the upper dual vector on the `Q`-fixed subspace using `μ'`. The second pairs
its negative factor with the positive factor and uses the mass relation. Eliminating
the two test support masses and continuing the resulting identity gives
`oppositeDualMap ℓ_Q = γ w` by `oppositeDualMap_lowerTest_of_pairing` and surjectivity of `E`.

The transfer to a normal basis member `K₁ ⊆ Q` preserves this value of the opposite map
for `ℓ_w = w ∘ E ∘ e_{K₁}`. In `regularForwardJacquetMap_coefficient` the lower coefficient
is `γ⁻¹` times the pairing of the forward vector with `oppositeDualMap ℓ_w`. Substitution
cancels `γ` and gives `L_s(v ⊗ ℓ_w)(m) = w(σ(φ m) E(v))`.
