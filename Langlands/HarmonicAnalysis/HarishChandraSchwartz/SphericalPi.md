# The spherical function `Ξ` of a finite product of groups

Lean module: `Langlands.HarmonicAnalysis.HarishChandraSchwartz.SphericalPi`,
namespace `Langlands.HarishChandraSchwartz`.

## Mathematical content

The module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.Spherical` defines the spherical
function

`Ξ(g) = ∫_K φ(k g) dk`, with `φ(p k) = δ(p)^{1/2}` (`iwasawaWeight`),

for a topological group `G` with subgroups `P`, `K`, `K` compact, `G = P K` (`IsIwasawaPair P K`),
a positive character `δ : P →* ℝ≥0ˣ` trivial on `P ∩ K`, and the Haar measure of total mass one on
`K` (`normalizedHaar`). This is the integral formula of J.-L. Waldspurger, *La formule de
Plancherel pour les groupes p-adiques, d'après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003),
235–333, section II.1 (printed pp. 250–252).

This module proves that the construction is multiplicative over finite products. Let `ι` be a
finite index type and, for each `i`, let `H i` be a group with subgroups `P i`, `K i`, a
factorization `H i = P i K i` and a positive character `δ i` of `P i` trivial on `P i ∩ K i`. Give
`∀ i, H i` the product subgroups `∏ P i`, `∏ K i` and the product character
`(p_i) ↦ ∏ δ i (p_i)`. Then

`Ξ((g_i)) = ∏_i Ξ_i(g_i)`.

The identity is an elementary consequence of the definition, not a result quoted from the
literature. It is used to compute `Ξ^M` for a block diagonal Levi subgroup `M ≅ ∏ GL_{n_i}` of
`GL_n` (module `Langlands.BaseChange.GeneralLinearBlockConstantTerm`), where Waldspurger's `Ξ^M`
(II.1, printed p. 252: `Ξ^M` is defined on `M` "comme on vient de définir `Ξ` sur `G`") becomes the
product of the spherical functions of the blocks.

## Declarations

Algebra (no topology):

- `isIwasawaPair_pi`: factorwise factorizations `H i = P i K i` give
  `∏ H i = (∏ P i)(∏ K i)`.
- `piSubgroupEval P i`: the `i`-th coordinate `∏ P i →* P i`, with `piSubgroupEval_apply`.
- `piCharacter δ`: the product character `∏ P i →* ℝ≥0ˣ`, `p ↦ ∏ δ i (p i)`
  (`piCharacter_apply`).
- `piCharacter_eq_one`: if each `δ i` is trivial on `P i ∩ K i`, the product character is trivial
  on `(∏ P i) ∩ (∏ K i)`.
- `iwasawaWeight_pi`: under the same hypothesis, the Iwasawa weight of the product is the product
  of the Iwasawa weights, `φ((g_i)) = ∏ φ_i(g_i)`. The proof factors each `g_i = p_i k_i` and
  uses `iwasawaWeight_mul` on the product and on each factor, together with the
  multiplicativity of the square root on `ℝ≥0`.

Topology and measure (for topological groups `H i`):

- `piSubgroupContinuousMulEquiv K`: the product subgroup `∏ K i`, with the subspace topology, is
  isomorphic as a topological group to the product `∀ i, K i`.
- `piContinuousMulEquiv e`: factorwise isomorphisms of topological groups `H i ≃ₜ* H' i` give an
  isomorphism `(∀ i, H i) ≃ₜ* ∀ i, H' i` (`piContinuousMulEquiv_apply`).
- `compactSpace_piSubgroup` (instance): a product of compact subgroups is compact.
- `xi_pi`: if each `H i` is second countable with its Borel σ-algebra and each `K i` is compact,
  and each `δ i` is trivial on `P i ∩ K i`, then

  `xi (isIwasawaPair_pi hPK) (piCharacter δ) g = ∏ i, xi (hPK i) (δ i) (g i)`.

## Proof of `xi_pi`

The product measure of the normalized Haar measures of the `K i` is a probability measure on
`∀ i, K i`; its image under the inverse of `piSubgroupContinuousMulEquiv K` is a Haar probability
measure on the compact group `∏ K i`, hence equals `normalizedHaar (∏ K i)` by uniqueness of the
Haar probability measure (`isHaarMeasure_eq_of_isProbabilityMeasure`). Second countability makes
the product σ-algebra the Borel σ-algebra (`Pi.borelSpace`). After the change of variables
(`integral_map_equiv`), the integrand at `k = (k_i)` is `φ((k_i g_i)) = ∏ φ_i(k_i g_i)` by
`iwasawaWeight_pi`, and the integral of a product of functions of separate coordinates against a
product measure is the product of the integrals (`integral_fintype_prod_eq_prod`).
