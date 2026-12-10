# The complexified nilradical and its action

For a parabolic pair `P` of a real reductive group, `ParabolicPair.nilradical`
is the sum `𝔫` of the positive restricted root spaces, a real subspace of the
ambient algebra contained in the Lie algebra `𝔤`.

`ParabolicPair.mul_sub_mul_mem_nilradical` shows that `𝔫` is closed under the
commutator `X Y - Y X`. The proof uses
`ParabolicPair.nilradical_eq_lieAlgebra_inf_contractionSpace`, which describes
`𝔫` as the vectors of `𝔤` contracted to zero by conjugation by the inverse
powers of `exp H₀`, for the regular element `H₀`. Conjugation is multiplicative,
so a product of two contracted vectors is contracted.

`ParabolicPair.complexNilradical` is the complex Lie subalgebra
`𝔫_ℂ = ℂ ⊗_ℝ 𝔫` of `complexLieAlgebra = ℂ ⊗_ℝ 𝔤`. It is the base change of
the preimage of `𝔫` in `𝔤`, and it is closed under the bracket because
`⁅a ⊗ X, b ⊗ Y⁆ = a b ⊗ ⁅X, Y⁆`. The construction is the one used for
`RealReductiveGroup.kAlgebra`. `ParabolicPair.one_tmul_mem_complexNilradical`
records that `1 ⊗ Y` lies in `𝔫_ℂ` for `Y` in `𝔫`.

For a bundled `(𝔤_ℂ, K)`-module `X`, `GKModule.nilradicalPower P X k` is the
subspace `𝔫_ℂ^k X`. The zeroth one is `X`, and `𝔫_ℂ^(k+1) X` is the complex
span of the vectors `Y · x` with `Y ∈ 𝔫_ℂ` and `x ∈ 𝔫_ℂ^k X`. So
`X.nilradicalPower P 1` is `𝔫_ℂ X`, and `X ⧸ 𝔫_ℂ X` is the space `H₀(𝔫, X)`
of `𝔫`-coinvariants used by Wallach, *Real Reductive Groups I* (1988), §3.7–3.8,
printed pp. 95–100. Over `ℂ`, `𝔫_ℂ X` equals the real span `𝔫 X`, because
`𝔫_ℂ` is the complex span of `1 ⊗ 𝔫`.

`GKModule.IsNilradicalFinitelyGenerated P X` means that `X` is finitely
generated over the enveloping algebra `U(𝔫_ℂ)`, acting through the restriction
of the Lie algebra action to `𝔫_ℂ`. It follows the pattern of
`GKModule.IsFinitelyGenerated`, which is finite generation over `U(𝔤_ℂ)`.
