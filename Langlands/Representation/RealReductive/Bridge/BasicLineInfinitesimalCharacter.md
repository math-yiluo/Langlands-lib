# Infinitesimal characters of basic representations along a line

Module `Langlands.Representation.RealReductive.Bridge.BasicLineInfinitesimalCharacter`.

## Definition

`Langlands.RealReductive.BasicLinePolynomialInfinitesimalCharacter R : Prop`, for a linear real
reductive group `R`: for every parabolic pair `P`, every representation `δ` of `M = ⁰M_P` and
all continuous parameters `ν₀`, `α ≠ 0` such that `(P, δ, ν₀)` is basic data
(`ParabolicPair.IsBasicData`), there are an element `z` of the centre of the enveloping algebra
`R.envelopingCenter` and a polynomial `p` of positive degree such that for every `s ∈ ℂ` the
Harish-Chandra space of `π_{δ, ν₀ + s α} = P.normalizedInduction δ (ν₀ + s α)` has an
infinitesimal character `ξ_s` (`HasInfinitesimalCharacterOnHarishChandraModule`) with
`ξ_s(z) = p(s)`.

## Mathematical content

By the infinitesimal character of normalized induction (Knapp 1986, Proposition 8.22), the
Harish-Chandra parameter of `π_{δ,ν}` is `Λ_δ + ν` on a Cartan subalgebra `𝔱 ⊕ 𝔞`, so along a
line of parameters it moves along an affine line, and the value of a central element is a
polynomial in `s` (Harish-Chandra isomorphism). The values cannot all be constant, because an
infinitesimal character has only finitely many Harish-Chandra parameters up to the Weyl group,
while the line is infinite. This is the affine dependence of infinitesimal characters on the
continuous parameter used by Clozel–Delorme 1990, §5.2, to separate the points of a family.

The module `Langlands.Representation.RealReductive.Bridge.BasicLineInfinitesimalCharacterProof`
proves `BasicLinePolynomialInfinitesimalCharacter R` for groups of inner type from
`InducedInfinitesimalCharacterStatement`, `HarishChandraParameterExistenceStatement` and
infinitesimal characters of the inducing data
(`basicLinePolynomialInfinitesimalCharacter_of_induced`).
