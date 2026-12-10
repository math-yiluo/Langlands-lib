# Smooth extension of stable orbital integrals on the compact Cartan subgroup: proof

Module `Langlands.Representation.RealReductive.UnitaryCartan.StableSmoothExtensionProof`.

The theorem `Langlands.RealReductive.unitaryStableSmoothExtension` proves
`Langlands.RealReductive.UnitaryStableSmoothExtensionStatement ι n p` for every finite index type
`ι`, every `n : ℕ` and every `p : ι → ℕ`. Its binders are those of the statement,
`(ι : Type u_1) [Fintype ι] (n : ℕ) (p : ι → ℕ)`. The statement's section declares
`[DecidableEq ι]`, but the proposition does not use it, so it is not a parameter. The proof
chooses decidable equality on `ι` classically. The axioms used are `propext`, `Classical.choice`
and `Quot.sound`.

The statement is in the module `Langlands.Representation.RealReductive.UnitaryCartan`. Let
`G = productUnitaryGroup ι n p`. Its factor `i` is `U(r_i, n - r_i)` with `r_i = min(p_i, n)`,
which is the compact `U(n)` when `p_i ≥ n`. Take a Haar measure `μG` on `G`, a constant `c > 0`
and a test function `f` (`IsTestFunction ι n p f`) whose stable orbital integrals vanish at every
regular point that is not elliptic (`HasNonEllipticStableVanishing ι n p μG c f`). The statement
says that there is a smooth function `F` on the angle coordinates `TorusAngles ι n` such that
`F θ = M.stableOrbitalIntegral f` for every regular angle `θ` (`vandermonde ι n θ ≠ 0`) and all
stable class measures `M` at `torusPoint ι n p θ` with constant `c`.

## Proof

The theorem `unitaryStableSmoothExtensionStatement_of`, in the module
`Langlands.Representation.RealReductive.UnitaryCartan.StableSmoothExtension`, derives the statement
from five propositions. For each, the Library proves it in the module named below.

- `UnitaryRegularStableClassMeasuresStatement ι n p`, the existence of stable class measures at
  regular points: `unitaryRegularStableClassMeasures ι n p`, module
  `UnitaryCartan.StableClassExistenceProof`.
- `UnitaryCasimirShiftStatement ι n p`, the Casimir shift of the characters: `unitaryCasimirShift p`,
  module `UnitaryCartan.CasimirShiftProof`.
- `TorusSchurCompletenessStatement ι n`, the completeness of the torus Schur functions:
  `torusSchurCompleteness ι n`, module `UnitaryCartan.TorusSchurCompletenessProof`.
- `TorusSchurOrthogonalityStatement ι n`, Weyl's orthogonality relations on the torus:
  `torusSchurOrthogonality ι n`, module `UnitaryCartan.TorusSchurOrthogonalityProof`.
- `TorusSchurDerivativeBoundStatement ι n`, the polynomial growth of the torus Schur functions
  and their derivatives: `torusSchurDerivativeBound ι n`, module
  `UnitaryCartan.TorusSchurDerivativeBoundProof`.

The proof applies `unitaryStableSmoothExtensionStatement_of` to these five theorems. The function
`F` that the result produces is `stableCharacterExpansion p μG c f`, the series
`∑_λ (|W| / (c N₀)) (∫_G f · conj(χ_λ) dμG) s_λ(θ)` over families `λ` of non-increasing
integral weights, where `N₀ = (n!)^{|ι|} (2π)^{|ι| n}`. The Markdown of
`UnitaryCartan.StableSmoothExtension` describes how its smoothness and its agreement with the
stable orbital integral are proved.

## Source

D. Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability for real groups*,
Lemma 2.9.2, specialized to products of unitary groups and their compact diagonal Cartan
subgroup. The route through the character expansion differs from Shelstad's argument; the
Markdown of `UnitaryCartan.StableSmoothExtension` compares the two.
