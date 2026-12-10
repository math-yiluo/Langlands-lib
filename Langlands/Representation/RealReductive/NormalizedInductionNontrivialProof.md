# Proof that normalized induced representations of nonzero representations are nonzero

The module `Langlands.Representation.RealReductive.NormalizedInductionNontrivialProof` proves

`normalizedInductionNontrivial (R : RealReductiveGroup 𝔸 G) : NormalizedInductionNontrivialStatement R`,

at the universe parameters `u`, `v`, `w` of the statement (module
`InducedCartanCharacterReductionStatement`): for a parabolic pair `P` of `R`, a Hilbert
representation `σ` of `M = P.zeroLeviSubgroup` on a nonzero space and `ν ∈ 𝔞_ℂ^*`, the space of
the normalized induced representation `P.normalizedInduction σ ν` is nonzero.

## Proof

The theorem applies `ParabolicPair.nontrivial_normalizedInduction` of the module
`InductionNontrivial` to `P`, `σ` and `ν`. The hypothesis of the statement that `R` has connected
real points is not used.

The argument of the module `InductionNontrivial`, in short: for `v ≠ 0` in the space `E` of `σ`,
extend `m ↦ Re ⟪v, σ(m) v⟫` from the closed subgroup `K ∩ M` to a continuous real function `b`
on `K` (Tietze), and average `k ↦ b(k) v` over `K ∩ M`:
`ψ(k) = ∫_{K ∩ M} σ(m) b(k m) v dm`. Then `ψ` is continuous with `ψ(k m) = σ(m)⁻¹ ψ(k)` for
`m ∈ K ∩ M`, and `Re ⟪v, ψ(1)⟫ = ∫_{K ∩ M} (Re ⟪v, σ(m) v⟫)² dm > 0`. The class of `ψ` in
`L²(K, E)` lies in the space of the induced representation (`toLp_mem_normalizedInductionSpace`,
module `InductionSmoothing`) and is nonzero, because a Haar measure on `K` charges every nonempty
open set.

## Route

The page of `InducedCartanCharacterReductionStatement` sketches a different argument: average a
smooth compactly supported function on `G` over `MAN` against `a^{ν+ρ} σ(m) v`. The proof here
averages over the compact group `K ∩ M` in the compact picture (Knapp 1986, Ch. VII, §1, printed
p. 169) and takes its smooth vectors from the module `InductionSmoothing`.
