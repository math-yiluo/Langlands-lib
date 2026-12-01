# An opposite Iwahori contraction basis at a prescribed cocharacter point

Module `Langlands.Representation.Plancherel.DynamicCentralContractionBasis`,
namespace `Langlands.Plancherel`.

`dynamic_oppositeIwahoriContractionBasis_cocharPoint χ t ht` concerns a
cocharacter `χ` of a smooth separated affine group scheme over a nonarchimedean
local field, and a unit `t` whose powers tend to zero. It states two facts about
the point `χ(t)` (`BruhatTits.DynamicUnipotentContainment.cocharPoint χ t`):

- it lies in the rational points of the centralizer of `χ`;
- it has an opposite Iwahori contraction basis
  (`Jacquet.HasOppositeIwahoriContractionBasis`) for the rational points of the
  dynamic radical `U(χ)`, the centralizer, and the opposite radical `U(χ⁻¹)`.
  In other words, arbitrarily small compact open subgroups `K` make `χ(t)` an
  Iwahori contraction for `(K, U(χ), Z(χ), U(χ⁻¹))`, and make `χ(t)⁻¹` one for
  `(K, U(χ⁻¹), Z(χ), U(χ))`.

The published `exists_dynamic_oppositeIwahoriContractionBasis` asserts the same
basis for some point of the centralizer. This module fixes the point. The proof
is the published one, with the contracting point taken to be `χ(t)` itself. The
inputs are:

- `cocharPoint_mem_centralizer` and `commute_cocharPoint`: membership and
  centrality;
- `eventually_cocharPoint_pow_conj_mem_ambient`, for `χ` and for
  `inverseCocharacter χ`: uniform contraction of compact subsets of the two
  radicals;
- `hasOppositeIwahoriContractionBasis_of_contraction`, together with the closed
  radicals, unique opposite factorization and the opposite big cell neighbourhood
  of the identity.

## Provenance

Internal. A fixed central contracting point is needed so that the central
exponents of Jacquet modules can be evaluated at the same point that defines the
Iwahori compressions. Waldspurger (2003), proof of VI.4.1, printed p. 307, uses
one element `a` of the split centre of `M'` together with compact subgroups with
Iwahori factorization.
