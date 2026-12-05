# Descent of `κ`-weighted orbital integrals to a block Levi subgroup

Module `Langlands.BaseChange.KappaOrbitalDescent`.

## Main result

`weightedOrbitalIntegral_eq_kappaConstantTerm_of_radicalPushforward`. Let `E` be a nonarchimedean
local field, `B` a block shape of `n`, `κ` a continuous character of `Eˣ`, and `d` a point of the
block Levi `M = B.Levi E` whose image in `G = GL_n(E)` is regular semisimple and whose centralizer
in `G` lies in the Levi subgroup. Assume `κ ∘ det` is trivial on the centralizers of `d` in `G` and
in `M`. Assume also that for every `a ∈ M` the commutator map `u ↦ x⁻¹ u⁻¹ x u`
(`twistedRadicalFibre 1 B x`), at `x = a⁻¹ d a`, carries the Haar measure
`orbitalDescentRadicalHaar` of the radical to `c · δ_P(x)^{1/2}` times itself. Take Haar measures
`μH` on the centralizer of `d` in `G` and `μA` on its centralizer in `M` that correspond under
`leviCentralizerEquiv`, a quotient measure `νG` compatible with `μG / μH`, and a quotient measure
`νM` compatible with `orbitalDescentLeviHaar / μA`. Then

`Λ^G_κ(φ, d) = μG(K) · c · Λ^M_κ(φ^κ_P, d)`,

where `Λ_κ` is `weightedOrbitalIntegral` for `κ ∘ det`, `K = GL_n(𝒪_E)` and
`φ^κ_P = kappaParabolicConstantTerm E B κ hκ φ`. The case `κ = 1` is the descent of ordinary
orbital integrals.

For `κ = 1` this is the descent of orbital integrals to a Levi subgroup of Henniart–Lemaire,
*Changement de base et induction automorphe pour GL_n en caractéristique non nulle*, Mém. SMF
124 (2011), II.4.5 (1), printed p. 86, at `σ = 1`. The `κ`-weighted form is not stated there;
it follows by the same computation, because the weight `κ ∘ det` factors through the Iwasawa
decomposition (see the proof).

## Proof

The proof follows the Library's `sigmaOrbitalIntegral_eq_constantTerm_of_radicalPushforward`
(module `TwistedOrbitalFibreIntegration`), with the identity twist and a weight.
`quotientMeasure_eq_smul_iwasawa` writes `νG` as `μG(K)` times the image of
`νM × μU × μK` under `(M_d a, u, k) ↦ G_d a u k`. The weight factors as
`κ(det(a u k)) = κ(det a) κ(det k)`, because elements of the radical have determinant one
(`BlockShape.determinant_eq_one_of_mem_unipotentSubgroup`). Moreover
`(a u k)⁻¹ d (a u k) = k⁻¹ x (x⁻¹ u⁻¹ x u) k` with `x = a⁻¹ d a`. Fubini and the pushforward
hypothesis turn the integral over `U × K` into `c · κ(det a) · φ^κ_P(x)`, by
`kappaParabolicConstantTerm_apply_unipotentSubgroup`. Integration over `M_d \ M` then gives the
weighted orbital integral on `M`.

## Auxiliary results

- `leviCentralizerEquiv`: when the centralizer of `leviEmbedding d` lies in the Levi subgroup,
  the block diagonal embedding identifies the centralizer of `d` in `M` with it, as topological
  groups.
- `pairwise_isCoprime_charpoly_of_isRegularSemisimple` and
  `glCentralizer_le_leviSubgroup_of_isRegularSemisimple`: the blocks of a regular semisimple block
  diagonal element have pairwise coprime characteristic polynomials, so its centralizer lies in
  the Levi subgroup (`glCentralizer_le_leviSubgroup`).
- `range_conj_eq_orbit` and `continuous_hasCompactSupport_weightedOrbitFunction`: at a regular
  semisimple element the conjugacy class is closed (`isClosed_regularSemisimpleOrbit`). Hence the
  weighted orbit function of a continuous compactly supported function is continuous and
  compactly supported on the quotient by the centralizer.
