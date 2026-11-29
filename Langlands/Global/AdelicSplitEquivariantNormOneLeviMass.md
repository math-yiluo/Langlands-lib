# The Iwasawa Levi mass of a split-component equivariant function on the norm-one Levi

Module `Langlands.Global.AdelicSplitEquivariantNormOneLeviMass`.

| Declaration | Kind |
| --- | --- |
| `StandardParabolicFamily.norm_sq_halfModulus_levi` | theorem |
| `StandardParabolicFamily.leviModulus_inv_mul_enorm_sq_splitComponent_mul` | theorem |
| `StandardParabolicFamily.exists_leviMass_le_normOneMass` | theorem |
| `SplitEquivariantNormOneLeviMassStatement` | definition (`Prop`) |
| `splitEquivariantNormOneLeviMass` | theorem, proves `SplitEquivariantNormOneLeviMassStatement` |

All declarations are proved, using only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Setting and notation

Let `fam` be a compatible standard parabolic family of a group `G` over a number field `F`, `J`
a standard index, `P = P_J`, `M = M_J`, and `ι = map F M G (l ≫ p)` the adelic Levi embedding.
`δ_P = fam.leviModulus J` is the Haar modulus of conjugation by `M(𝔸)` on `U_J(𝔸)`, and
`δ_P^{1/2} = fam.halfModulus J` is `parameterPower F P (halfModulusParameter F P)`. `A_M` is the
canonical split-centre subgroup of `M(𝔸)` (`RestrictionSplitCentre.canonicalSubgroup F M`), and
`M(𝔸)¹` is the norm-one subgroup `normOneSubgroup F M`. A function `φ : G(𝔸) → ℂ` is split-component
equivariant (`IsSplitComponentEquivariant (fam.p J) (fam.l J) φ`) if
`φ(ι(a) g) = δ_P^{1/2}(a) φ(g)` for `a ∈ A_M`. This is Lapid's condition defining `A^n_P`.

## The half modulus

`norm_sq_halfModulus_levi`: `|δ_P^{1/2}(m)|² = δ_P(m)` for `m ∈ M(𝔸)`.

*Proof.* The parabolic `P_J` is connected (`dynamicConnected`), so
`δ_P^{1/2}(p) = √(Δ(p))` for the modular character `Δ` of `P(𝔸)`
(`halfModulus_eq_sqrt_modularCharacter`). By `adelicParabolicModulus`, `Δ` equals the parabolic
modulus, and `leviModulus` is that modulus at the Levi point.

## Invariance under the split component

`leviModulus_inv_mul_enorm_sq_splitComponent_mul`: for split-component equivariant `φ`,
`b ∈ A_M`, `m ∈ M(𝔸)` and `k ∈ G(𝔸)`,

`δ_P(b m)⁻¹ |φ(ι(b m) k)|² = δ_P(m)⁻¹ |φ(ι(m) k)|²`.

*Proof.* `φ(ι(b m) k) = δ_P^{1/2}(b) φ(ι(m) k)` by equivariance, so
`|φ(ι(b m) k)|² = δ_P(b) |φ(ι(m) k)|²` by the previous theorem. The modulus is multiplicative,
`δ_P(b m) = δ_P(b) δ_P(m)`, and `δ_P(b) ≠ 0, ∞` cancels.

## The norm-one mass

`exists_leviMass_le_normOneMass`: for a compact `E ⊆ M(𝔸)` there are a compact
`E₁ ⊆ M(𝔸)¹` and `C ≥ 0` such that for every continuous split-component equivariant `φ`, every
`x ∈ M(𝔸)¹` and every `k ∈ G(𝔸)`,

`∫_E δ_P(e)⁻¹ |φ(ι(x e) k)|² de ≤ C ∫_{E₁} |φ(ι(x n) k)|² dn`,

with Mathlib's Haar measure `de` on `M(𝔸)` and `dn` on `M(𝔸)¹` (lower Lebesgue integrals of
`‖·‖ₑ²`). `E₁` and `C` depend only on `E`. `SplitEquivariantNormOneLeviMassStatement`
quantifies this over all such data, and `splitEquivariantNormOneLeviMass` proves it.

*Proof.* Take the split component `a : A → M` of the family (`(fam.isCompatible J).splitComponent`)
and its decomposition. The characters restrict injectively (`centralSplitTorusCharacter`,
`characterRestrict_injective_of_centralSplitTorusCharacter`) with finite-index image
(`characterRestrictionFiniteIndexStatement`). The multiplication map
`D(a, n) = positivePointMap(a) n` from the positive points of `A` times `M(𝔸)¹` to `M(𝔸)` is a
homeomorphism (`normOneDecomposition`). It carries the product of the normalized positive Haar
measure `μ₊` and Haar measure on `M(𝔸)¹` to Haar measure on `M(𝔸)`
(`measurePreserving_normOneDecomposition`). Let `E_+` and `E₁` be the two coordinate projections
of the compact set `D⁻¹(E)`, and put `C = μ₊(E_+)`. Write `W(m) = δ_P(m)⁻¹ |φ(ι(m) k)|²`. Then:

1. Since `x` has norm one, `δ_P(x e) = δ_P(e)` (`leviModulus_mul_normOne`), so the left side is
   `∫_E W(x e) de`.
2. Transport the integral to the product coordinates. The positive points `positivePointMap(a)`
   lie in `A_M` (`imageSubgroup_eq_canonicalSubgroup`) and are central
   (`positivePointMap_commute`). Hence `W(x D(a, n)) = W(positivePointMap(a) · x n) = W(x n)` by
   the invariance theorem.
3. The indicator of `E` at `D(a, n)` is at most the product of the indicators of `E_+` at `a`
   and of `E₁` at `n`. By `lintegral_prod_mul` the product integral is at most
   `μ₊(E_+) ∫_{E₁} W(x n) dn`.
4. On `M(𝔸)¹`, `δ_P(x n) = 1` (`leviModulus_eq_one_of_mem_normOne`), so
   `W(x n) = |φ(ι(x n) k)|²`.

## Use

Combined with `RadicalInvariantLeviMassStatement` (module
`Langlands.Global.AdelicRadicalInvariantLeviMass`), this bounds the local `L²` mass of
`φ ∈ A^2_P` on a compact right translate of `ι(x) g` by its mass on a compact translate
`x E₁` inside the norm-one Levi. That is the form in which the square-integrability condition
of `A^2_P` is stated on `K × M(F) \ M(𝔸)¹` (`isSquareIntegrableInducedForm_iff_normOneLeviSquare`,
module `Langlands.Global.AdelicSquareIntegrableInducedNormOne`).
