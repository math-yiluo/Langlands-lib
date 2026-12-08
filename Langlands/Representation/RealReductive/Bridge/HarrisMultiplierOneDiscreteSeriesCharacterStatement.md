# Harish-Chandra's character formula on the multiplier-one Harris group

The file states `Langlands.RealReductive.Bridge.HarrisMultiplierOneDiscreteSeriesCharacterStatement`
and does not prove it. It is Harish-Chandra's formula for the character of a discrete
series on the regular elements of a compact Cartan subgroup, specialized to the
multiplier-one subgroup `H = ker ν` of the real points `G` of a Harris similitude group and
written with the Library's Harris objects.

## The group and its compact Cartan subgroup

At the real place `τ` the chart `pointMatrices D C · τ` identifies `H` with a unitary
group in `n` variables: of signature `(n - 1, 1)` at the distinguished place
`C.distinguished` and compact at the other places. So `H` is connected with compact centre,
and `q = ½ dim(H/K_H) = n - 1`. The elements of `H` whose matrices are all diagonal form a
compact Cartan subgroup `T ≅ ∏_τ U(1)^n`; such an element is regular exactly when the
diagonal entries `d τ` are distinct at every place. The Weyl group `W_K` of `(K_H, T)` is
`harrisSignatureWeylSubgroup`: the permutations fixing the negative coordinate at the
distinguished place, and all permutations at the others.

## The statement

Fix a central character `χ`, a Haar measure `μ` on the norm-one group `G₁`, a discrete
series `P` of `G` (`RealRepresentation.IsDiscreteSeries`) with central character `χ⁻¹`, and
an irreducible `(𝔤, K)`-submodule `S` of its compact-finite vectors. The group `H` acts on
the Hilbert closure of `S` by `harrisSummandAction`, which the module
`Langlands.Shimura.PEL.HarrisPacketSummandRestriction` proves continuous, unitary and
topologically irreducible.

The infinitesimal character is the hypothesis on `ν : I → Fin n → ℂ`. The complexified Lie
algebra of `H` is `HarrisUnitaryLieAlgebra n I = ∏_τ 𝔤𝔩_n(ℂ)`, acting on `S` through
`harrisPacketUnitaryPairInclusion`. In the block `τ` the Gelfand central elements
`VermaCentral.gel n k` act by the scalar `VermaShifted.character n (ν τ)`, the scalar by
which they act on a vector of weight `ν τ` annihilated by the strictly lower matrix units.
Since these elements generate the centre of `U(𝔤𝔩_n(ℂ))`, this fixes the infinitesimal
character, whose Harish-Chandra parameter in the block `τ` lies in the Weyl orbit of the
shifted coordinates `ν τ p + p` (up to the Weyl-invariant shift discussed below).

The conclusion gives a function `Ψ : H → ℂ`, a family `e` of permutations and integral
weights `ℓ τ : Fin n → ℤ` such that

- each `ℓ τ` is strictly decreasing and its entries are a permutation of the shifted
  coordinates: `ℓ τ (s p) = ν τ p + p` for a permutation `s`;
- `Ψ` is a regular character function of the action (`IsMultiplierOneRegularCharacter`):
  it is continuous on the regular elements of `H`, and for every test function on `G₁` with
  central character `χ` supported in `H` it is integrable against the test function, and
  its integral is the trace of the integrated operator;
- at every regular `g ∈ H` with diagonal entries `d`,

  `Ψ(g) = (-1)^(n-1) sgn(e) · Σ_{k ∈ W_K} sgn(k) ∏_{τ, i} d_{τ, k⁻¹ e⁻¹ i}^{ℓ_{τ, i}} / ∏_τ ∏_{i < i'} (d_{τ, i} - d_{τ, i'})`,

  written with `harrisSignatureWeylAlternant`, `harrisWeylSign` and
  `harrisWeylDenominator`.

The values of `Ψ` on the other Cartan subgroups, its uniqueness and the Weyl integration
formula are not part of the statement.

## Relation to Harish-Chandra's theorem

Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966),
§41, Theorem 16, p. 96, with its proof on pp. 96–100, proves the following for a connected
semisimple group with a compact Cartan subgroup `T₀`, acceptable (the half-sum of the
positive roots analytically integral) as assumed from §39, p. 90, on. Every discrete
series `ω` has a regular parameter `λ₀` such that `λ₀ - ρ` is analytically integral on
`T₀`, the infinitesimal character of `ω` is that of `λ₀`, and on the regular elements of
`T₀` the character of `ω` is `(-1)^q Σ_{w ∈ W_K} det(w) ξ_{wλ₀} / Δ`. Here
`Δ = ∏_{α > 0} (ξ_{α/2} - ξ_{-α/2}) = ξ_δ ∏_{α > 0} (1 - ξ_{-α})` is taken over the roots
positive on `λ₀`, and `δ` is their half-sum. Knapp, *Representation theory of semisimple
groups* (1986), Theorem 12.7, p. 436, states the same formula in this normalization for
linear connected semisimple groups on which the half-sum is analytically integral, with
`W_K = W(T : G)` for connected `G` (p. 310, before Theorem 9.20). In both, the character
is a locally integrable function, analytic on the regular set, that represents the
distribution character.

*Descent to `H`.* Write `H = ∏_τ U(p_τ, q_τ)` with `p_τ + q_τ = n`, let
`H₀ = ∏_τ SU(p_τ, q_τ)` and let `Z = ∏_τ U(1)` act by scalars in each block.
Multiplication `H₀ × Z → H` is surjective; in the block `τ` its kernel is
`{(ζ I, ζ⁻¹) : ζⁿ = 1}`. The group `H₀` is linear, connected and semisimple, and the
half-sum is analytically integral on its diagonal torus `T₀`, since `SL_n(ℂ)` is simply
connected; so the theorems above apply to `H₀`. An irreducible unitary representation
`ω` of `H` with square-integrable coefficients is scalar on `Z`, by `z ↦ ∏_τ z_τ^{c_τ}`
with `c_τ ∈ ℤ`. Its pullback to `H₀ × Z` is `ω₀ ⊗ z^c` with `ω₀ = ω|_{H₀}`, which is
irreducible (`H = H₀ Z`) and a discrete series of `H₀`. The two factors are compatible on
the kernel: `ω₀(ζ I) = ζ^{c_τ}` in the block `τ` for `ζⁿ = 1`. The character of `ω` at
`t = z t₀`, with `t₀ ∈ T₀` and `z ∈ Z`, is `z^c` times that of `ω₀` at `t₀`; the
compatibility makes this independent of the decomposition.

*Integrality on the actual torus.* Let `T ≅ ∏_τ U(1)^n` be the diagonal torus of `H`,
with coordinates `λ = (λ_{τ, p})` on its Lie algebra. Take `λ` restricting to `λ₀` on the
Lie algebra of `T₀` and to the differential of `z^c` on that of `Z`, so that
`Σ_p λ_{τ, p} = c_τ`. Let `ρ = ((n - 1)/2 - p)_p` in each block, the half-sum of the
upper-triangular roots, with coordinate sum `0`. The characters of `T₀` are the
restrictions of those of `T`, so in each block `λ_τ - ρ = a_τ + r_τ (1, …, 1)` with
`a_τ ∈ ℤ^n` and `r_τ ∈ ℝ`, and `Σ_p a_{τ, p} + n r_τ = c_τ`. The roots are trivial on the
scalars, so the formula gives `ω₀(ζ I) = ζ^{Σ_p a_{τ, p}}` in the block `τ`, and the
compatibility gives `Σ_p a_{τ, p} ≡ c_τ (mod n)`. Hence `r_τ ∈ ℤ`: `λ - ρ` is an integral
weight of `T`. Then each `wλ - δ = w(λ - ρ) + (wρ - δ)` is integral, since `wρ - δ` is a
sum of roots, and multiplying Harish-Chandra's formula for `ω₀` by `z^c` gives, at
regular `t ∈ T`,

  `Θ_ω(t) = (-1)^q Σ_{w ∈ W_K} det(w) ξ_{wλ - δ}(t) / ∏_{α ∈ Δ⁺} (1 - ξ_{-α}(t))`,

a quotient of characters of `T`. The statement asks for a function `Ψ` on all of `H`
that is continuous on the regular elements (Harish-Chandra's function is analytic there)
and represents the trace of the integrated operators for the Haar measure `μ.comap` of
`μ` along the inclusion of the open subgroup `H` into `G₁`, the trace being the operator
trace of `ClozelRealPlace.HasTrace`; its values on the regular elements of `T` are those
of `Θ_ω`.

The statement translates the formula into diagonal coordinates as follows.

- *Integral shift.* Once the denominator is taken over the upper-triangular positive
  roots (next item), whose half-sum is `ρ`, multiply the numerator and the denominator by
  the character `ξ_{ρ_ℤ}` of `T`, where `ρ_ℤ = (n - 1 - p)_p` in each block, so that
  `ρ_ℤ - ρ = ((n - 1)/2)(1, …, 1)` is Weyl-invariant. The denominator becomes
  `ξ_{ρ_ℤ} ∏_{α > 0} (1 - ξ_{-α}) = ∏_{i < i'} (t_i - t_{i'})` in each block, the product
  of Vandermonde determinants `harrisWeylDenominator`, and `ξ_{wλ - ρ}` becomes `ξ_{wb}`
  with the unsorted weight `b = (λ - ρ) + ρ_ℤ = λ + ((n - 1)/2)(1, …, 1)`, an integral
  weight by the previous paragraph. A vector of weight `ν τ` annihilated by the strictly
  lower matrix units has the infinitesimal character of the parameter `ν τ - ρ`, and
  after the shift that is the orbit of `(ν τ p + p)_p`; so `b_τ` is a permutation of
  `(ν τ p + p)_p`.
- *Chamber.* Harish-Chandra's `δ` and denominator are taken over the roots positive on
  `λ`. Sort `b`: choose `e` with `b = e⁻¹ · ℓ`, that is `b_{τ, e_τ⁻¹ i} = ℓ_{τ, i}`, where
  `ℓ` is strictly decreasing in each block. Its entries are integers, and in each block a
  permutation of `(ν τ p + p)_p`. The difference `b - λ` is constant in each block, so `b`
  and `λ` determine the same positive roots, the images under `e⁻¹` of the
  upper-triangular ones. The Weyl denominator `ξ_δ ∏_{α ∈ Δ⁺} (1 - ξ_{-α})` is
  alternating, so changing to the upper-triangular roots multiplies it by `sgn(e)`. This
  accounts for the factor `sgn(e)`. The monomial `ξ_b` is `∏ y_{τ, e_τ⁻¹ i}^{ℓ_{τ, i}}`,
  with the exponents `ℓ` at the coordinates `e⁻¹ i`, so the numerator becomes the
  `W_K`-alternant of that monomial.
- *Sign.* The sign `(-1)^q` is `(-1)^(n-1)`, since only the distinguished place is
  noncompact. At a compact place the factor is Weyl's character formula.

## Why the focused form

The general form of this theorem is a statement in `Langlands.RealReductive` about any
real reductive group with a compact Cartan subgroup. It needs Hilbert representations,
discrete series, the regular set and regular character functions, compact Cartan
subgroups with their roots and `W_K`, and infinitesimal characters for that structure. At
Library commit `7bd9b3b46c2efa8d004ab4a07e7b2e99ea4065fa`, the directory
`Langlands/Representation/RealReductive/` defines Hilbert representations
(`Representation.lean`), the group `⁰G` (`SplitComponent.lean`), traces of integrated
operators (`IntegratedOperator.lean`) and the products of unitary groups with their
diagonal tori (`UnitaryCartan.lean`, without representations), but none of the other
objects. The focused form uses only the Library's Harris objects, and would be the
instance of the general form at `H`.

## Use

`Langlands.Shimura.KottwitzReal.HarrisMultiplierOneWeylCharacterStatement` (module
`Langlands.Shimura.PEL.HarrisEllipticCharacterWeylReduction`) asks for the same kind of
function at the inverse `g⁻¹`, written with `harrisInverseWeylQuotient` and the shifted
highest weight of an algebraic coefficient. For a packet member, the module
`Langlands.Shimura.PEL.HarrisUnitaryBlockInfinitesimalCharacter` gives the hypothesis on
`ν` with `ν τ p` the negative of the highest-weight coordinate at `(τ, p)`. Inversion
replaces `ℓ` by `-ℓ`. The identity `∏_{i < i'} (d_i⁻¹ - d_{i'}⁻¹) = (-1)^{n(n-1)/2} ∏_{i < i'} (d_i - d_{i'}) / ∏_i d_i^{n-1}`
turns the result into the shifted highest-weight monomial. The reversal of each block, of
sign `(-1)^{n(n-1)/2}`, is absorbed into the permutation `e`.
