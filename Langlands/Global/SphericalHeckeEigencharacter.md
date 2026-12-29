# Spherical Hecke eigencharacters without Haar measures

This module defines, for an arbitrary group, the finite sums that express the action of a
spherical Hecke operator on fixed vectors, and the relation "the Hecke operators act on the
fixed vectors of `P` through the eigencharacter of an unramified principal series". It contains
definitions only.

## Definitions

All definitions are in the namespace `Langlands.Global`. Let `G` be a group, `V` a complex
vector space and `act : G → V → V` any map; in applications `act` is a representation. Let `K`
and `B` be subgroups of `G`, and `g ∈ G`.

- `doubleCosetCosets K g : Set (G ⧸ K)` is the set of left cosets `(k g) K` with `k ∈ K`, that
  is, the cosets `hK` contained in the double coset `KgK`.
- `sphericalHeckeSum act K g x = ∑ᶠ c ∈ doubleCosetCosets K g, act c.out x`. The representative
  `c.out` of the coset `c` is chosen by `Quotient.out`.
- `sphericalHeckeValue Φ K g = ∑ᶠ c ∈ doubleCosetCosets K g, Φ c.out` for `Φ : G → ℂ`.
- `HasSphericalEigencharacter act K B θ P`, for `θ : G → ℂ` and `P ⊆ V`, is the conjunction of
  1. some nonzero `x ∈ P` satisfies `act k x = x` for all `k ∈ K`;
  2. there is `Φ : G → ℂ` with `Φ (b * k) = θ b` for all `b ∈ B` and `k ∈ K`, such that every
     `x ∈ P` fixed by all `act k` (`k ∈ K`) satisfies
     `sphericalHeckeSum act K g x = sphericalHeckeValue Φ K g • x` for every `g ∈ G`.

`finsum` is used for the sums. In the intended setting `K` is a compact open subgroup of a
totally disconnected locally compact group, so `KgK/K` is finite and the sums are ordinary
finite sums.

## Mathematical meaning

Let `G` be the points of a split reductive group over a non-archimedean local field, `K` a
hyperspecial maximal compact subgroup and `B` a Borel subgroup with `G = BK` (Iwasawa
decomposition). Normalize Haar measure by `vol(K) = 1`. Let `(π, V)` be a smooth
representation.

- For a `K`-fixed vector `x`, the operator `π(1_{KgK})x = ∫_{KgK} π(h) x dh` equals
  `∑_{hK ⊆ KgK} π(h) x`, because each coset `hK` contributes `∫_K π(hk) x dk = π(h) x`. So
  `sphericalHeckeSum` is the action of the characteristic function of `KgK` in the spherical
  Hecke algebra `H(G, K)`. No Haar measure needs to be chosen.
- Let `θ = χ δ_B^{1/2}` with `χ` an unramified character of `B` (trivial on `B ∩ K`, and on the
  unipotent radical). Then `Φ(bk) = θ(b)` defines a function on `G` (well defined because
  `G = BK` and `θ` is trivial on `B ∩ K`). It is the spherical vector of the normalized induced
  representation `I(χ) = Ind_B^G χ`, normalized by `Φ(1) = 1`. Since `I(χ)^K` is a line,
  `π(1_{KgK})Φ = c(g) Φ` for a scalar `c(g)`. Evaluating at `1` gives
  `c(g) = ∑_{hK ⊆ KgK} Φ(h) = sphericalHeckeValue Φ K g`. The map `1_{KgK} ↦ c(g)` is the
  character of `H(G, K)` attached to `χ`, i.e. the Satake transform evaluated at `χ`.
- `HasSphericalEigencharacter act K B θ P` therefore says: `P` has nonzero `K`-fixed vectors,
  and `H(G, K)` acts on the `K`-fixed vectors of `P` by the character attached to `χ`. For an
  irreducible unramified representation this says that its Satake parameter is the Weyl orbit of
  `χ`. By the Satake isomorphism, the characters of `H(G, K)` correspond exactly to the Weyl
  orbits of unramified characters.

When `G ≠ BK`, the function `Φ` is not determined by `θ`. The definition then only asks for some
`Φ`, so in that case it carries less information. It is intended for groups with an Iwasawa
decomposition.

References: W. Casselman, *The unramified principal series of p-adic groups I. The spherical
function*, Compositio Math. 40 (1980); B. Gross, *On the Satake isomorphism*, in *Galois
representations in arithmetic algebraic geometry*, LMS Lecture Note Ser. 254 (1998).
